import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s37461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 891797393312579610) (lf 155653)) (node (lf 125355869642914) (lf 125356540198966) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 1103478675124649996) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693613) (lf 999892582073188360) (lf 7315693613) (lf 7315693613))) (node (node (lf 3020038157) (lf 11543085063) (lf 972891874627551264) (lf 3020038157)) (node (lf 7449468971) (lf 8412616112101741101100) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429617172) (lf 137999849668640) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 109957203165195) (lf 909831590682116158) (lf 14161207443)) (node (lf 12886417590) (lf 1035933474257322048) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287955625001034) (lf 1130534360165761072) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 6125012668180596998164) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 10469851164) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235375299) (lf 1117018059967332442) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 855765297221763080) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7969687076654419230742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3506553) (lf 999900282681540634) (lf 1204363)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 909831583300042760) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 15301927012) (lf 1071957877390688292) (lf 385035)) (node (lf 11215908654132681342992) (lf 9371954890327439704108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376071239) (lf 1103475378200330276) (lf 6376071239) (lf 6376071239)) (node (lf 893021) (lf 891789696731185164) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 116557561544788) (lf 999910180299456586) (lf 116558232961156)) (node (lf 4362592311) (lf 8412670170690432434248) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130517868430622782) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 891794094777696276) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 9372063005305799114848) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365639) (lf 891795194289242120) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 7453223278585886048278) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 999890383049900064) (lf 4630683653)) (node (lf 26941055082509) (lf 868442) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1130493676490096662) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 972888576092618760) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 94564040146955) (lf 999900283486847014) (lf 1433735)) (node (lf 2523172) (lf 8486403093894271664182) (lf 2523172) (lf 2523172)) (node (lf 729173) (lf 134702523793446) (lf 729173) (lf 729173)) (node (lf 69826438225983) (lf 7305676342096147333132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214780937) (lf 139647037456474) (lf 8781623061066245931070) (lf 2214780937)) (node (lf 1144019871287591070) (lf 1026930673317609544) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 139653010940110) (lf 1103500669518282826) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326247) (lf 7674611227969055965204) (lf 3326247) (lf 3326247))) (node (node (lf 2214846493) (lf 1026906483659063324) (lf 2214846493) (lf 2214846493)) (node (lf 1646665) (lf 137999715434504) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 90162369658888) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 855785094336987158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 130854232637472) (lf 1630343)) (node (lf 130304007577741) (lf 17046683754) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1130534358420930582) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 7674755355251759988778) (lf 11879456909)) (node (lf 101717107859607) (lf 9150620988537844842550) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1130512369530224682) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 7969876222341210996748) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 1144040758250029158) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115490054320) (lf 9371954912317672259668) (lf 106115490054320) (lf 106115490054320)) (node (lf 123710025212113) (lf 765688905285599240) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 7969876226739257507860) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 138002668584968) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084331) (lf 936838887815544840) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 7674737329858134196246) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 6272631660065350516762) (lf 286739)) (node (lf 125355869642884) (lf 139650191573046) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436432397) (lf 1103489670241091596) (lf 5436432397) (lf 5436432397)) (node (lf 15906676909) (lf 936845484885409800) (lf 15906676909) (lf 15906676909))) (node (node (lf 3020136461) (lf 12214255623) (lf 828755800930730020) (lf 3020136461)) (node (lf 11879702699) (lf 9371846803936382615596) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 16845832224) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 109960223342664) (lf 1071961177267748926) (lf 1220629)) (node (lf 136352328261814) (lf 8412724209487914467392) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287405265141786) (lf 138001998348358) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 7010456383720266088468) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 7822194192156302082076) (lf 103914386186381) (lf 103914386186381)) (node (lf 6778593349) (lf 1144040757645852762) (lf 6778593349) (lf 6778593349)) (node (lf 1603340847750594628) (lf 936830091722391560) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522881) (lf 792716001010778134) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3375485) (lf 7969885237237047148570) (lf 1597587)) (node (lf 7181017131) (lf 136352864600136) (lf 7181017131) (lf 7181017131)) (node (lf 7449747535) (lf 138001058529300) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712428351662) (lf 891820483057057800) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647199) (lf 15435874315) (lf 8191246171619522560036) (lf 647199)) (node (lf 1369129474381414416) (lf 9371981911925203976236) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5570617367) (lf 134702523777060) (lf 5570617367) (lf 5570617367)) (node (lf 2056381) (lf 6125057699778824273932) (lf 2056381) (lf 2056381))) (node (node (lf 188435) (lf 123151745499147) (lf 999917876880851032) (lf 188435)) (node (lf 8523341871) (lf 9371900862525073948744) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1130534361105285182) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 999880487445200916) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 900805693421453340) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 9372063008604333998182) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 999881586956746760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 7305658333195195957270) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 136348502523915) (lf 972870983906312224) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 126458870415456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 134702523662358) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 999913472794427400) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1008900883859898412) (lf 8191327237512327004198) (lf 1695919)) (node (lf 1499191) (lf 954863182601158710) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1130512369261789222) (lf 8120901705) (lf 8120901705)) (node (lf 1720444884026638398) (lf 8191120057635816423436) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5972959253) (lf 1035951068658057312) (lf 7969903274725300846660) (lf 5972959253)) (node (lf 35738356162593) (lf 1117002666804592712) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621381278) (lf 1130525566220091472) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375405) (lf 882806691967041556) (lf 3375405) (lf 3375405))) (node (node (lf 4362346513) (lf 1144000075715526684) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852103) (lf 138000520839176) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 104457765650440) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 936849887629803542) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 85767946993675) (lf 936856480001851424) (lf 1138699)) (node (lf 8707709976289488486564) (lf 819749697295401004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680003) (lf 1130500273828397082) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1144014369970962486) (lf 8781623050071129653290) (lf 1204243)) (node (lf 105015642841239) (lf 9372062982216054931510) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1130522265135022122) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935))) (node (node (lf 85772310036618) (lf 136348770959466) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033746499) (lf 1035944469642133588) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095064) (lf 909804095508938760) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 11543461932) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 138003608223752) (lf 14564270277) (lf 14564270277)) (node (lf 61030076604459) (lf 101166210138120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7674755344256643710998) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 7453232287984164061210) (lf 1106053)) (node (lf 10847144912193109417990) (lf 123158187999296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6241738765) (lf 1130517865075179532) (lf 6241738765) (lf 6241738765)) (node (lf 61030076833839) (lf 108863999754248) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6346382602072256233604) (lf 13422878792) (lf 828759099465662500) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 134703730999328) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 7674539165976971395084) (lf 25233924214) (lf 25233924214))) (node (node (lf 172037) (lf 1117002668079775816) (lf 972885284000301124) (lf 172037)) (node (lf 21072691226) (lf 1026926275271098432) (lf 21072691226) (lf 21072691226)) (node (lf 761947) (lf 138002669437008) (lf 761947) (lf 761947)) (node (lf 3408153) (lf 7674539170375017906196) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 7379517370382741323804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 1026943867457142880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603340847750348836) (lf 693636807732150280) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3211591) (lf 891795194289324054) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3473789) (lf 8781559990880253329434) (lf 872488965)) (node (lf 783720904639398026) (lf 125358553464916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1130514567077117972) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 999906875724562440) (lf 1958065) (lf 1958065))) (node (node (lf 1187975) (lf 16644137080) (lf 7453250308979743342630) (lf 1187975)) (node (lf 106114751766673) (lf 864791190053584950) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856315781190) (lf 1130512369127571492) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1941725) (lf 7453223273088327909388) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 125353654517850) (lf 7453376422963449479230) (lf 819742003734659206)) (node (lf 140200686117047) (lf 109958277054536) (lf 140200686117047) (lf 140200686117047)) (node (lf 8523620447) (lf 1130525565414785092) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 7453223277486374420500) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 9150485866255372320796) (lf 6375858207) (lf 6375858207)) (node (lf 6912860231) (lf 134700106678280) (lf 6912860231) (lf 6912860231)) (node (lf 13208400238163494748198) (lf 765696601867108360) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375445) (lf 6494019608349008805910) (lf 3375445) (lf 3375445)))) (node (node (node (lf 882795696851353733) (lf 10469212171) (lf 972874282441244704) (lf 882795696851353733)) (node (lf 130304007577771) (lf 126459138850916) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 1130511268676403222) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 855785095679164458) (lf 2214731789)) (node (lf 1396180759832092694) (lf 1008906378532306998) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 66526963769429) (lf 1130522264866586662) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 891813890684928012) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1261056276323024904) (lf 1144037459110920203) (lf 7969903275824812474438) (lf 1261056276323024904)) (node (lf 106115691421881) (lf 1026937269984641108) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 1130534362850115672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 972878684514615316) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 138001460477960) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892553) (lf 114354578259976) (lf 1892553) (lf 1892553)) (node (lf 3539291) (lf 7453340372176197894166) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 936857579513495584) (lf 614411)) (node (lf 8707709976289488437388) (lf 8412580083304722071596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1130512368456482842) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 675616912067182604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 105559156588555) (lf 972878686393663536) (lf 1812127763)) (node (lf 135801968320663) (lf 900825485704495168) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204616) (lf 138001058758704) (lf 136354006204616) (lf 136354006204616)) (node (lf 3383707) (lf 828744804740546580) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 9372062998708729348180) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 675621309442588680) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7969930269934786052116) (lf 3391803) (lf 3391803))) (node (node (lf 6778298403) (lf 11543593004) (lf 6778298403) (lf 6778298403)) (node (lf 6107553867) (lf 1130485979237498892) (lf 6107553867) (lf 6107553867)) (node (lf 13355938164705535279146) (lf 936839987327189000) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408231) (lf 7969930271034297679894) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 891813891624452122) (lf 1597573)) (node (lf 1035923583015338118) (lf 136352327729216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052440094292082700) (lf 1130485979774369812) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13503584176538181550126) (lf 122058139484168) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774704907278172292) (lf 1106010) (lf 882806693040783396) (lf 774704907278172292)) (node (lf 16040452263) (lf 94565114265644) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 138003205521440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 765688905285763084) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 116557561413716) (lf 972886383511928902) (lf 117108525670533)) (node (lf 12953559197) (lf 1116998268758081600) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1130511271360757822) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 792714901499150356) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 819740901202378780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 9150621011627589025888) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369543845) (lf 792716001010696200) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 999881586956828694) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 101166210138144) (lf 1409392645)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1130534358286712852) (lf 14027448519) (lf 14027448519)) (node (lf 15906513073) (lf 972886377069330440) (lf 15906513073) (lf 15906513073))) (node (node (lf 1302667) (lf 819749699509993516) (lf 891813892429758502) (lf 1302667)) (node (lf 864788446912544912) (lf 9371810780636921724982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 1130525563267301412) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 828753600296828940) (lf 2089087) (lf 2089087))) (node (node (lf 819742003734659206) (lf 9329000538) (lf 7969903271426765963326) (lf 819742003734659206)) (node (lf 140200551833759) (lf 1008916274808094792) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451359) (lf 1103500669249847366) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 828753600833699860) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 134700509380616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 909811792090447880) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 8191120063133374562326) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 819740903148535836) (lf 111063023042592) (lf 319495)) (node (lf 130303739125901) (lf 15435907174) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206729) (lf 1130517865746268182) (lf 15101206729) (lf 15101206729)) (node (lf 2056371) (lf 6272559594774731063308) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 7453340383171314171946) (lf 5435957257)) (node (lf 101717107957911) (lf 8486511180285328752694) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 1117018059967332363) (lf 8191327255104513048646) (lf 6107144219)) (node (lf 869299194305118384) (lf 8412724220483030745172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517664) (lf 693631310173929480) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 8191210134026410508308) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 138001997414408) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711983305) (lf 792723697592205320) (lf 16711983305) (lf 16711983305)) (node (lf 3342687) (lf 7674728322658879438870) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1663115) (lf 1116978477548142603) (lf 936859778536783904) (lf 1663115)) (node (lf 4228259887) (lf 9371810775139363586092) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429731908) (lf 1130525562596212762) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 974951) (lf 7231799293808627335180) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 7969885249331675054128) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 954868681233039424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398212635) (lf 1103496269726875696) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521677) (lf 10469720092) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 1117015860944044122) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 747678904554258440) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 6125012669280108625942) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 109963377180726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 1130493675819008012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 882798990016725000) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 765696601867157530) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 909811792090497050) (lf 286725)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432453) (lf 1130500272888872972) (lf 5436432453) (lf 5436432453)) (node (lf 892973) (lf 882802288551657480) (lf 892973) (lf 892973))) (node (node (lf 24740957888517) (lf 11543830572) (lf 999917870841004064) (lf 24740957888517)) (node (lf 4228243495) (lf 8486403088396713525292) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 138000118136864) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 936853188446388286) (lf 12013756563)) (node (lf 136352328261814) (lf 105560230543424) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625000986) (lf 134702926594110) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293453) (lf 6272586620770541846548) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 1144039658134208602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1035953273856082082) (lf 882786895388639240) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 738672804677025814) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7453340374375221149722) (lf 1335435)) (node (lf 25841543503907) (lf 125357748158536) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465227) (lf 1130496974890811412) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 936853181466918920) (lf 17114718383) (lf 17114718383))) (node (node (lf 647179) (lf 15301640203) (lf 7453340379872779288612) (lf 647179)) (node (lf 1369121227842879504) (lf 1026915280154820652) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6376071191) (lf 1130496975964553252) (lf 6376071191) (lf 6376071191)) (node (lf 25502253148) (lf 909804095509102604) (lf 25502253148) (lf 25502253148))) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 972891881070067792) (lf 954848892909928580)) (node (lf 8523358271) (lf 8486457146985404858440) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 1103500668712976446) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 909808493555613716) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 864776897476165660) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276696404100) (lf 1117018059967381604) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029808365607) (lf 909809593067159560) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 7969732112650693017622) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 101166478606368) (lf 4630814725)) (node (lf 59926672416805) (lf 16643981402) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 999910174259494920) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 94567328858156) (lf 1071957877524906022) (lf 1695879)) (node (lf 2523156) (lf 900819988146356278) (lf 2523156) (lf 2523156)) (node (lf 6510288969) (lf 138001058676774) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884563640414) (lf 7453250294686092181516) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959255) (lf 139646433181707) (lf 7674737355146901635140) (lf 5972959255)) (node (lf 9371810785588483047582) (lf 9150611991234194735176) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123160269275294) (lf 1130525565817438282) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 7969759133148945661972) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 1035913683048022044) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453701) (lf 137999849668616) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 91262015504392) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 882806692101259286) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1140924421) (lf 954848888546885643) (lf 909831583300042784) (lf 1140924421)) (node (lf 103915460010125) (lf 139654620758136) (lf 103915460010125) (lf 103915460010125)) (node (lf 696403) (lf 137999044313114) (lf 696403) (lf 696403)) (node (lf 2040053) (lf 7305577262904345001996) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 100064618692662) (lf 7969903260431649685546) (lf 14026940557)) (node (lf 135802102669479) (lf 9371981917422762115126) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1103492970789290026) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 7453376395475658784780) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 1144040757645852683) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 1026937270387376212) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 792710503452475400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 7453376399873705295892) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 134704670638088) (lf 14564270279) (lf 14564270279)) (node (lf 59930564976683) (lf 972867685371379720) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 7969885235038023893014) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 6493992588950267789338) (lf 548883)) (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 6241738821) (lf 1130512367516958732) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 972874282441244680) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 7305676355290286866468) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 954857685043019820) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 138001460477984) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371723958) (lf 7231817308207136849932) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 172051) (lf 109958276907019) (lf 891820490707484740) (lf 172051)) (node (lf 16644571321) (lf 1008911876761583680) (lf 16644571321) (lf 16644571321)) (node (lf 1810525) (lf 134703731900490) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7231817312605183361044) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 774704903854850076) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512325) (lf 136347495776346) (lf 4899512325) (lf 4899512325)) (node (lf 1603340847750594596) (lf 972858889278226440) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3547567) (lf 101165136347158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3391869) (lf 7674755346455666966554) (lf 1597603)) (node (lf 7181033515) (lf 139651399532616) (lf 7181033515) (lf 7181033515)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 1958125) (lf 909834881834975240) (lf 1958125) (lf 1958125))) (node (node (lf 647215) (lf 1106026) (lf 7969930278730879074340) (lf 647215)) (node (lf 106114751783085) (lf 1116987273641803820) (lf 106114751783085) (lf 106114751783085)) (node (lf 7986733127) (lf 1130507971080994852) (lf 7986733127) (lf 7986733127)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 253975) (lf 123154631229530) (lf 1071975470918910040) (lf 253975)) (node (lf 96114251527134608588390430) (lf 1008916274136957000) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510338139) (lf 1103490773510832196) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 6125057704176870785044) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 8265042150715703230492) (lf 6375596059) (lf 6375596059)) (node (lf 5302198343) (lf 1144050653250650218) (lf 5302198343) (lf 5302198343)) (node (lf 65427854647335) (lf 1071939182068416520) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 7453232285785140805654) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 139647037456395) (lf 101166881308704) (lf 11074183301)) (node (lf 97318390292645) (lf 15033253984) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 138001058545686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 999917870841004040) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 1035922481624170540) (lf 828759099868315690) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 729161) (lf 1130514568285077542) (lf 729161) (lf 729161)) (node (lf 140204310388959) (lf 828759097855049740) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972860937) (lf 123152416636939) (lf 7969930296323065118788) (lf 5972860937)) (node (lf 175926223028272) (lf 1144024264971468872) (lf 175926223028272) (lf 175926223028272)) (node (lf 139652943691934) (lf 1103512764549021776) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 891813891221798932) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 8412724189696705167388) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453641) (lf 16443179016) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 107756703186952) (lf 1892581) (lf 1892581)) (node (lf 3440987) (lf 972878684648833046) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 85771235835932) (lf 972885277557686304) (lf 106507)) (node (lf 8707655931444491223180) (lf 9371765739143089799212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 679955) (lf 138001058578458) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 855785096081817648) (lf 1543675923)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 1130525563669954602) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 675621310113693716) (lf 3449251) (lf 3449251))) (node (node (lf 86871821664394) (lf 1144050653854679160) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570617411) (lf 9150621005030519259220) (lf 5570617411) (lf 5570617411)) (node (lf 123709958095056) (lf 936825693675814920) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 138004682096648) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 882796790993436680) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7969903249436533407766) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 7453250302382673575962) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 125357211287616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315480589) (lf 1130525561656688652) (lf 7315480589) (lf 7315480589)) (node (lf 69826438324303) (lf 111063023042568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 702640716170477700) (lf 13422911560) (lf 7674638258362913259556) (lf 702640716170477700)) (node (lf 12819226795) (lf 1008900880974168108) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 138002265882656) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 7969687071156861091852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 696341) (lf 1144024265575612488) (lf 999906881764573252) (lf 696341)) (node (lf 172627486654490) (lf 9371972915721065496640) (lf 172627486654490) (lf 172627486654490)) (node (lf 6241869853) (lf 134704671424600) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 7969687075554907602964) (lf 3490073) (lf 3490073))) (node (node (lf 990878240020267148) (lf 7822239228152575868956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 9150612004428334268512) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 82465519747080) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 909809593067241494) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 101166075904032) (lf 1409359877)) (node (lf 95669055742090) (lf 126458065109076) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 1130517865612050452) (lf 7449731143) (lf 7449731143)) (node (lf 16040730801) (lf 1071964470836232200) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302673) (lf 17046757502) (lf 828759099599880230) (lf 1302673)) (node (lf 12953460909) (lf 8412580088802280210486) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856315781142) (lf 1130514568150859812) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1941693) (lf 7674584201973245181964) (lf 1941693) (lf 1941693))) (node (node (lf 86871553228934) (lf 126452897726554) (lf 7969885257028256448574) (lf 86871553228934)) (node (lf 140200686117039) (lf 1117002666804461640) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701903) (lf 1130514570432561222) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 7969732111551181389844) (lf 3227941) (lf 3227941))) (node (node (lf 10671579287) (lf 9371846795140289593372) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 137998641561608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 101165404733448) (lf 15504007367) (lf 15504007367)) (node (lf 3391829) (lf 828755799991205910) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 10470121500) (lf 104465953177632) (lf 1105927)) (node (lf 103915460059301) (lf 15301689444) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 1130512368188047382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1144008872681259052) (lf 891813892698193962) (lf 3288473613)) (node (lf 1396180759362191382) (lf 1026920777310224438) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510288981) (lf 1130525563401519142) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443547838) (lf 909828289194442764) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269787) (lf 1144037459983581280) (lf 8191264204709729747014) (lf 1269787)) (node (lf 106115691421873) (lf 116555346821204) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 999900282278887444) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 9371954881531346681884) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 134703328296968) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999689) (lf 118753161641992) (lf 16711999689) (lf 16711999689)) (node (lf 3162463) (lf 7969849206241004863510) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 85769020735495) (lf 972886377069330464) (lf 1155211)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1103492969715548186) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570256915) (lf 1008911876090232843) (lf 7453340386469849055280) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 9150485886046581620800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 1130507971886301232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178761) (lf 7010438369321756573716) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521691) (lf 105563585773596) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624713411) (lf 1026943867054456922) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 693635708220506120) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 8191327227616722354196) (lf 3440955) (lf 3440955))) (node (node (lf 3020201989) (lf 136350985551916) (lf 3020201989) (lf 3020201989)) (node (lf 6107521091) (lf 1130488178260787212) (lf 6107521091) (lf 6107521091)) (node (lf 13355929156955920744490) (lf 972868784883023880) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 8191327228716233981974) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 909828290133966874) (lf 1204359)) (node (lf 1035927981061849222) (lf 139650862661696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802479628) (lf 134700106776596) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17114718439) (lf 130854232637448) (lf 17114718439) (lf 17114718439))) (node (node (lf 139275) (lf 1138778) (lf 891813892295540772) (lf 139275)) (node (lf 16040583343) (lf 1116987273641672748) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 138003608223776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16711884985) (lf 101164465258508) (lf 16711884985) (lf 16711884985))) (node (node (lf 85771907383428) (lf 1008922874092453972) (lf 999907981276201030) (lf 85771907383428)) (node (lf 12684992669) (lf 1144019866924957760) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 1130512370872401982) (lf 761941) (lf 761941)) (node (lf 3293467) (lf 101165002129428) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651824268) (lf 9150404801462079504412) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 954873085387358340) (lf 9371981940512506298464) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307497435301) (lf 101165136265224) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424585) (lf 6272631657866327261206) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 891803990382395424) (lf 2483134469)) (node (lf 26941055131685) (lf 15033172058) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1130488178931875862) (lf 14966989007) (lf 14966989007)) (node (lf 1712305) (lf 999907975236206600) (lf 1712305) (lf 1712305))) (node (node (lf 1433739) (lf 954857684640038923) (lf 909828290939273254) (lf 1433739)) (node (lf 12282388643) (lf 900819987072614454) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1130534359360454692) (lf 6510288981) (lf 6510288981)) (node (lf 69826975227999) (lf 7453232280287582666764) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214780949) (lf 136348502523994) (lf 8191264200311683235902) (lf 2214780949)) (node (lf 864796144030826654) (lf 9150593976835685220424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 1130525565549002822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 954848890023739420) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 137999044263944) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 936833390257324040) (lf 16577781959) (lf 16577781959)) (node (lf 3539285) (lf 7305703369191469744150) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 114361557975072) (lf 581639)) (node (lf 103915728511141) (lf 136354877866086) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399313) (lf 1103500666028621846) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 100064618561590) (lf 7453367404769078444074) (lf 3288604689)) (node (lf 105015777091751) (lf 9150593966940080570422) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 138001058709546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7674701295563557027852) (lf 3195139) (lf 3195139))) (node (node (lf 6107160603) (lf 1144039658738401380) (lf 8781623065464292442182) (lf 6107160603)) (node (lf 106115624304824) (lf 8486511196778003169364) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738332016672) (lf 76967961526280) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 7305793440084505690132) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 134703730999304) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040009) (lf 101166075904008) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 7969876227838769135638) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 1116978478823964700) (lf 972888576092618784) (lf 1155085)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731860) (lf 1130534358689366042) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 8191327243009885143088) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9150539929242110165056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 1130517867491098672) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 7674521155976508391444) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 123155772080156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161600707) (lf 1144037459110920282) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 765693303332175880) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 828747003898052630) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 1130494775330652172) (lf 113263322349706) (lf 113263322349706)) (node (lf 893035) (lf 891806189405683720) (lf 893035) (lf 893035)) (node (lf 3441003) (lf 101165404782618) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 936833390257373210) (lf 548869)) (node (lf 125355399856260) (lf 12214681654) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241787979) (lf 134702523580428) (lf 6241787979) (lf 6241787979)) (node (lf 1941733) (lf 891809487940616200) (lf 1941733) (lf 1941733))) (node (node (lf 1946263557) (lf 11543085067) (lf 1071975465952673824) (lf 1946263557)) (node (lf 7449468967) (lf 900814490588217388) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 138000520839200) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 6493947545257412608012) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1008916277022687304) (lf 972881985465417790) (lf 14161240211)) (node (lf 136352328261814) (lf 1116998268757950528) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955624935450) (lf 138001461477438) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162383) (lf 6493947549655459119124) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 139648446742556) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 126450951569498) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 891794094777597960) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 747680004065984534) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7674728324857902694426) (lf 1597579)) (node (lf 3154485291) (lf 126457259802696) (lf 3154485291) (lf 3154485291)) (node (lf 5436465223) (lf 1130500273425743892) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 972881979022753800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253959) (lf 15301959780) (lf 7674737337554715590692) (lf 253959)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973270551) (lf 1103478676735262756) (lf 5973270551) (lf 5973270551)) (node (lf 2056429) (lf 936825693675978764) (lf 2056429) (lf 2056429))) (node (node (lf 116558702747780) (lf 1117009263874179083) (lf 999913478834339920) (lf 116558702747780)) (node (lf 69823350956087) (lf 954873079279550536) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 1130522266477199422) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 936830091722489876) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 9150449837458353291292) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1144039658134257764) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 936831191234035720) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 828753600967917590) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 1105931) (lf 891806189405683744) (lf 10000375941)) (node (lf 59926672416781) (lf 17046683738) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1130496975025029142) (lf 14966972615) (lf 14966972615)) (node (lf 203417570787410) (lf 1071967769371164680) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1433759) (lf 1008900883591462956) (lf 7453340380972290916390) (lf 1433759)) (node (lf 20669825044) (lf 9150485880549023481910) (lf 20669825044) (lf 20669825044)) (node (lf 8120967257) (lf 1130507971215212582) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563640382) (lf 7674611223571009454092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972877321) (lf 139647305891930) (lf 7969885260326791331908) (lf 5972877321)) (node (lf 1144019320927797406) (lf 1035937872572366920) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 139653010940062) (lf 1130534361910591562) (lf 139653010940062) (lf 139653010940062)) (node (lf 3244331) (lf 7453277320681902964756) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 85769021243420) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 138000118136840) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 96760244731912) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 891813891356016662) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899086345) (lf 954848892238331932) (lf 972881979022753824) (lf 4899086345)) (node (lf 130303739076749) (lf 7379517379178834346028) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1130494776270176282) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7453151215494289850380) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 100064887128118) (lf 8191264189316566958122) (lf 14027202705)) (node (lf 135802102669463) (lf 1116992771199942710) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930389) (lf 1130514568553513002) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7969885229540465754124) (lf 3318163) (lf 3318163))) (node (node (lf 711654513434574986) (lf 136348502524010) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 882782497342062600) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 138003205521416) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076801099) (lf 999889283538255880) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 8191246163922941165590) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7453223280784909303834) (lf 548899)) (node (lf 10846928735012479320070) (lf 116561118134336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7315480645) (lf 1130514566540247052) (lf 7315480645) (lf 7315480645)) (node (lf 69826438324327) (lf 104465953177608) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 12885426183) (lf 7453250307880231714852) (lf 95118293082253)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 134703462531104) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 237589) (lf 109960491778120) (lf 909834889216999492) (lf 237589)) (node (lf 4228210715) (lf 9150593972437638709312) (lf 4228210715) (lf 4228210715)) (node (lf 6510321755) (lf 138002266783818) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 774704904928591900) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042054213) (lf 139646433312858) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 999880487445102600) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 855766396733489174) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7969903251635556663322) (lf 7158066364012550996100)) (node (lf 7181000739) (lf 14227816532) (lf 7181000739) (lf 7181000739)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 16040960177) (lf 936856480001851400) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 8191327236412815376420) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1144008871808679980) (lf 11879702701) (lf 11879702701)) (node (lf 6375923735) (lf 1103489671851704356) (lf 6375923735) (lf 6375923735)) (node (lf 2007261) (lf 828752500785184780) (lf 2007261) (lf 2007261))) (node (node (lf 450583) (lf 125353386082394) (lf 7305793463174249873470) (lf 450583)) (node (lf 106115691372719) (lf 1026930672914874440) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 1103496271069052996) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293473) (lf 828752501322055700) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 8412616103305648078876) (lf 4228112407) (lf 4228112407)) (node (lf 6912811079) (lf 134699569741832) (lf 6912811079) (lf 6912811079)) (node (lf 13208400242012121219142) (lf 84664543035400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 7969741119849947774998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 10469212167) (lf 891809487940616224) (lf 13221666949)) (node (lf 103915728511147) (lf 136354475212896) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 1130507970141470742) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 1071975465952673800) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 94565113888779) (lf 7453277332776530870314) (lf 1187857)) (node (lf 65425170161687) (lf 8486457137089800208438) (lf 65425170161687) (lf 65425170161687)) (node (lf 991321) (lf 1103496269055787046) (lf 991321) (lf 991321)) (node (lf 140203773386943) (lf 7969786150348663422988) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972959241) (lf 123154631311456) (lf 8191327254005001420868) (lf 5972959241)) (node (lf 175926223028256) (lf 9372062992111659581512) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1130534362313244752) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 909828289731313684) (lf 3506477) (lf 3506477))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964745) (lf 16845832200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999717) (lf 108856349032456) (lf 16711999717) (lf 16711999717)) (node (lf 3473755) (lf 999900282413105174) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 999906875724562464) (lf 221195)) (node (lf 8707709976289488486540) (lf 7379562415175108132908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1130507970409906202) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 891813893100847152) (lf 1812111379)) (node (lf 105015642742935) (lf 8265042170506912530496) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671304) (lf 1130534359763107882) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 6272568606372032331796) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 1144050653250650123) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 1117009263874359380) (lf 5570650179) (lf 5570650179)) (node (lf 123709958062288) (lf 972854491231649800) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522871) (lf 7969903248337021779988) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 1103463281961631756) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13355938164705535475786) (lf 891803990382395400) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 8191264178321450680342) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7453277323980437848090) (lf 1204357)) (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436383245) (lf 1130534357749841932) (lf 5436383245) (lf 5436383245)) (node (lf 13503516619794991923246) (lf 114361557975048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 14228185172) (lf 7969786163542802956324) (lf 774698310208405636)) (node (lf 16040452267) (lf 1026915279752085548) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 138002668584992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233924184) (lf 8191048000041778364428) (lf 25233924184) (lf 25233924184))) (node (node (lf 5704491029) (lf 116557292978260) (lf 909835988728627270) (lf 5704491029)) (node (lf 21072527386) (lf 1035933474525855808) (lf 21072527386) (lf 21072527386)) (node (lf 6510321749) (lf 138003608961118) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 8191048004439824875540) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651873428) (lf 819740900128636956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377215173) (lf 9371972933313251541088) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789605) (lf 738672804676943880) (lf 15369789605) (lf 15369789605)) (node (lf 3293511) (lf 936831191234117654) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 909817289648668704) (lf 2483101701)) (node (lf 94569476931722) (lf 14227947604) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1103500665894404116) (lf 7449862223) (lf 7449862223)) (node (lf 1941713) (lf 909835981346619400) (lf 1941713) (lf 1941713))) (node (node (lf 1433745) (lf 17046683659) (lf 855785095410728998) (lf 1433745)) (node (lf 11879686289) (lf 864791191127326774) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557378146326) (lf 1103496268921569316) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1810621) (lf 7969732107153134878732) (lf 1810621) (lf 1810621))) (node (node (lf 100065692762246) (lf 9060565082) (lf 8191246185913173721150) (lf 100065692762246)) (node (lf 140200686117023) (lf 1144024264971337800) (lf 140200686117023) (lf 140200686117023)) (node (lf 8523604059) (lf 1103496271203270726) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 8781388850795878055956) (lf 3309861) (lf 3309861))) (node (node (lf 12819095707) (lf 954848888949997596) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 134700240912392) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007335) (lf 855768595756695560) (lf 15504007335) (lf 15504007335)) (node (lf 3424597) (lf 7453250300183650320406) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 774704906874748956) (lf 107764488110112) (lf 73735)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 1103492969447112726) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 666609712812425228) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 864791188308672523) (lf 909828291207708714) (lf 2214731785)) (node (lf 105015777091763) (lf 1116992771199811638) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 1130534359494672422) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555359906676926) (lf 936849886958714892) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1946378259) (lf 125351439925259) (lf 7969930297422576746566) (lf 1946378259)) (node (lf 106115691389105) (lf 1117009263874228308) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 666609712007053320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 7453340371076686266388) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 138001863180296) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040037) (lf 122052099178504) (lf 2040037) (lf 2040037)) (node (lf 3277151) (lf 7305793441184017317910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1269899) (lf 85771235967004) (lf 999907975236206624) (lf 1269899)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 116562394103954) (lf 1130514567479771162) (lf 116562394103954) (lf 116562394103954)) (node (lf 1040503) (lf 6272568601973985820684) (lf 1040503) (lf 1040503))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9371846814931498893376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 1130512369932877872) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 7231799298206673846292) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 109961632350236) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1035951066443415642) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 81366008102920) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8781623037976501747732) (lf 3473723) (lf 3473723))) (node (node (lf 6778363941) (lf 139649520484396) (lf 6778363941) (lf 6778363941)) (node (lf 7181393995) (lf 137998104789004) (lf 7181393995) (lf 7181393995)) (node (lf 13355938164155175485482) (lf 792726996127137800) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457383) (lf 8781623039076013375510) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 936849887898239002) (lf 1335431)) (node (lf 1035927981531652230) (lf 116561655005256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285399777292) (lf 137998641659924) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040911055) (lf 882809985133166600) (lf 16040911055) (lf 16040911055))) (node (node (lf 139271) (lf 15033491552) (lf 936849888569327652) (lf 139271)) (node (lf 8781505959783715651750) (lf 1008900881645305900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834291348) (lf 138004682096672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 855760899175350284) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 1026937269984591883) (lf 936859785516154954) (lf 954848892909928580)) (node (lf 105565801250972) (lf 9372062987713613070400) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241820701) (lf 1103492972131467326) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 855765297221861396) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 1117015860944126048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 855766396733407240) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 6493992586751244533782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 909818389160312864) (lf 4630618117)) (node (lf 26941055131661) (lf 15301640282) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 137998775877654) (lf 16040730831) (lf 16040730831)) (node (lf 130857723101360) (lf 1071965570347876360) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695883) (lf 954857688331354156) (lf 936849888703545382) (lf 1695883)) (node (lf 12282388627) (lf 8265042165009354391606) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1130496976098770982) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227967) (lf 7674593209172499939340) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1543675913) (lf 136347495645195) (lf 7969930293024530235454) (lf 1543675913)) (node (lf 1144019871287656622) (lf 9371954905720602493000) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862863) (lf 1130534361642156102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 6494019607249497178132) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 16844587016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15503777959) (lf 972862187813158920) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 7453277321781414592534) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 118759604551712) (lf 1237127)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1130522263792844822) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 100064886997046) (lf 7674728333653995716650) (lf 5436088337)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 1130507971483648042) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 6107127827) (lf 1117019160485757030) (lf 8781650087062056714310) (lf 6107127827)) (node (lf 106115624304816) (lf 1008922871877861460) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944727638820388896) (lf 738667307118723080) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 1144000075715657756) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 138002265882632) (lf 13490512069) (lf 13490512069)) (node (lf 136354878750920) (lf 891802890870751240) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408225) (lf 8191237156723686408214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 24740957921293) (lf 1144000076319801372) (lf 999910174259494944) (lf 24740957921293)) (node (lf 3154468903) (lf 900814489514475564) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 134701180551200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974903) (lf 7969669056758351577100) (lf 974903) (lf 974903))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 882809992917844030) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1008911876090445888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1103500667773452336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7969669061156398088212) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 125354795368476) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235342531) (lf 1035953265466703962) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 792714901499052040) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7305604289999667413014) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 12214550582) (lf 125905692565637) (lf 125905692565637)) (node (lf 13826089098) (lf 1103475376589717516) (lf 13826089098) (lf 13826089098)) (node (lf 7315742765) (lf 909820588183601160) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 855768595756744730) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286731) (lf 3482023) (lf 972862187813208090) (lf 286731)) (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529803) (lf 1130507969470382092) (lf 7315529803) (lf 7315529803)) (node (lf 1941677) (lf 909823886718533640) (lf 1941677) (lf 1941677))) (node (node (lf 3020005381) (lf 11543863340) (lf 828753601907441700) (lf 3020005381)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 16443179040) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114783927) (lf 828747003226963980) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 999903583229689918) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 1144019866924826688) (lf 16644513974) (lf 16644513974)) (node (lf 12765561280206010400794) (lf 134703329247300) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211535) (lf 828747003763834900) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230805) (lf 7379472334386467536924) (lf 121506572230805) (lf 121506572230805)) (node (lf 5704851525) (lf 1117019159478976602) (lf 5704851525) (lf 5704851525)) (node (lf 55531981545509) (lf 909808493555515400) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506497) (lf 765694402843901974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7453376403172240179226) (lf 1335443)) (node (lf 3020251171) (lf 13422641224) (lf 3020251171) (lf 3020251171)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 999903577189629960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385055) (lf 15436144742) (lf 7969885242734605287460) (lf 385055)) (node (lf 1369129474381430800) (lf 9150620983040286703660) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6376022087) (lf 1130500274499485732) (lf 6376022087) (lf 6376022087)) (node (lf 2056413) (lf 972854491231813644) (lf 2056413) (lf 2056413))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1071971072872398928) (lf 1237015)) (node (lf 8523341879) (lf 9150539933640156676168) (lf 8523341879) (lf 8523341879)) (node (lf 123160135106716) (lf 1130525565012131902) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211553) (lf 972858889278324756) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 7822320292945868685340) (lf 2080595991) (lf 2080595991)) (node (lf 4899528771) (lf 1117019159479009382) (lf 4899528771) (lf 4899528771)) (node (lf 65428391780391) (lf 972859988789870600) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 7231871356900223533078) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 9328869383) (lf 909820588183601184) (lf 11074117765)) (node (lf 59926403915789) (lf 125359358771296) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1130500273559961622) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 972891874627551240) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 8191246172719034187814) (lf 1695903)) (node (lf 20669825044) (lf 9371846809433940754486) (lf 20669825044) (lf 20669825044)) (node (lf 794713) (lf 1130511269750145062) (lf 794713) (lf 794713)) (node (lf 1720444884563509310) (lf 7969759128750899150860) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214764553) (lf 1026943867054456843) (lf 8191246189211708604484) (lf 2214764553)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 1103500669920936016) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309867) (lf 855785094202769428) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 1116978477548650524) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 134701985955848) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 12348293128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 909828289865531414) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 85770967400476) (lf 891820483057057824) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 819749696221659180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 745555) (lf 1130496975293464602) (lf 745555) (lf 745555)) (node (lf 2007253) (lf 7674512144379207122956) (lf 2007253) (lf 2007253))) (node (node (lf 114361021636748) (lf 1116992772206690358) (lf 8191327239711350259754) (lf 114361021636748)) (node (lf 105015642841255) (lf 1144014369366818870) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762026697) (lf 1130517867088445482) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326211) (lf 8781559983183671934988) (lf 3326211) (lf 3326211))) (node (node (lf 86871888846986) (lf 136347495776267) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 9371972926716181774420) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764496) (lf 891789696731021320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 7969885233938512265236) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 134705073340424) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801067) (lf 765703198936973320) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 8781541974282720559126) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 12885639232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730061) (lf 1103496267310956556) (lf 5033730061) (lf 5033730061)) (node (lf 61030076833871) (lf 107764488110088) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293049477) (lf 12885426187) (lf 7969759141945038684196) (lf 95118293049477)) (node (lf 16040468655) (lf 954857686116761644) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 138001997414432) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704491029) (lf 1117002667811340360) (lf 936856486981271620) (lf 5704491029)) (node (lf 21072691242) (lf 8486529200181396406336) (lf 21072691242) (lf 21072691242)) (node (lf 6241869909) (lf 134704134553680) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 1144050653250650202) (lf 6778691653) (lf 6778691653)) (node (lf 13134568224772871192612) (lf 1071938082556772360) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 882787994900365334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3441021) (lf 8191264180520473935898) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 123159530176596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 1958097) (lf 972885277557686280) (lf 1958097) (lf 1958097))) (node (node (lf 1187979) (lf 16644104312) (lf 828755801064947750) (lf 1187979)) (node (lf 12953460911) (lf 9372062976718496792620) (lf 12953460911) (lf 12953460911)) (node (lf 7986536471) (lf 1103490771363348516) (lf 7986536471) (lf 7986536471)) (node (lf 2007229) (lf 7305649320498383061004) (lf 2007229) (lf 2007229))) (node (node (lf 100615985488019) (lf 125351037190155) (lf 7969876249829001691198) (lf 100615985488019)) (node (lf 106115691372703) (lf 1035937872303833160) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338127) (lf 1103500669115629636) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 7305649324896429572116) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 900805694495195164) (lf 6375596055) (lf 6375596055)) (node (lf 6912794691) (lf 137998104625160) (lf 6912794691) (lf 6912794691)) (node (lf 13208400242012121219110) (lf 747682203089190920) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 8191102048734865047574) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 909823886718533664) (lf 13221798021)) (node (lf 97318390292621) (lf 139653010145376) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 1103489670912180246) (lf 5436465225) (lf 5436465225)) (node (lf 2023651) (lf 1071978764487606280) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 94567328989228) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 1396180759832092710) (lf 9150539923744552026166) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 53332287332425) (lf 1130517866820010022) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 882806691430170636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1261056276323024916) (lf 1144037459715145824) (lf 8781623064364780814404) (lf 1261056276323024916)) (node (lf 175926222913568) (lf 1008922871206723668) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051153) (lf 1103503968992739416) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522861) (lf 936849887495585812) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1008892085552283676) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 134702925594632) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 111055640723464) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 1071957876451164182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 1008892084880637963) (lf 909835981346619424) (lf 352267)) (node (lf 8707709974640019669132) (lf 864785692495446060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1130511268944838682) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 5682272791614206427148) (lf 991351) (lf 991351))) (node (node (lf 5570207763) (lf 105562176700480) (lf 909828291610361904) (lf 5570207763)) (node (lf 135802505322647) (lf 8412616123096857378880) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007636) (lf 134702523875376) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 94568469331996) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 1144030862041235540) (lf 6644392003) (lf 6644392003)) (node (lf 123709823844560) (lf 1071933684510195720) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359035) (lf 8191264177221939052564) (lf 3359035) (lf 3359035))) (node (node (lf 3020202019) (lf 126455380754476) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 909818389160312840) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359079) (lf 8781559988681230073878) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 882806692369694746) (lf 1335429)) (node (lf 819750800901554310) (lf 12885770304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285802479684) (lf 1103464382010146836) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13503584176538449985582) (lf 118759604551688) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 774704907479523466) (lf 14227767307) (lf 855785095276511268) (lf 774704907479523466)) (node (lf 12819226791) (lf 1035922479141044268) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 134704670638112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 8781343810401557757964) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670547) (lf 116554273030155) (lf 936857586492899398) (lf 117108525670547)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 138004682702958) (lf 794717) (lf 794717)) (node (lf 3195163) (lf 765693303332274196) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651873420) (lf 8486322014807327686684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182341) (lf 1035951066711900256) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 747680004065902600) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 972859988789952534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 972867685371379744) (lf 4630585349)) (node (lf 95668988559498) (lf 136353669906516) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448523) (lf 1130525562193559572) (lf 14027448523) (lf 14027448523)) (node (lf 1941681) (lf 936857579513495560) (lf 1941681) (lf 1941681))) (node (node (lf 1695889) (lf 17046790270) (lf 882806693175001126) (lf 1695889)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856315682838) (lf 1103500666968145956) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 1126034063100707004) (lf 8781388846397831544844) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 100066162565254) (lf 7114276875) (lf 7674755366246876266558) (lf 100066162565254)) (node (lf 140200551833775) (lf 8412724213885960978504) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 1130517868967493702) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 6494001592850987663380) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 137998775795720) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911047) (lf 891797393312530440) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 7969759134248457289750) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 108863999754272) (lf 188423)) (node (lf 103915460059277) (lf 139653278580836) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 1130514567211335702) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 6124985642184786214924) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 972878685991010346) (lf 3288473609)) (node (lf 101717107957927) (lf 1144014369366687798) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 1103478677137915946) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 972878683977744396) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442067) (lf 1117018060974129252) (lf 8191291226307494019142) (lf 50029725442067)) (node (lf 106115557171377) (lf 1144030862041104468) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 675616911396012040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 7969849205141493235732) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 1035913683316555804) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039095364) (lf 134703462531080) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876169) (lf 765702099425329160) (lf 1876169) (lf 1876169)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1400971) (lf 1116978477548142599) (lf 1071965570347876384) (lf 1400971)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1130517866014703642) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 105562445267008) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189259) (lf 1130514568956166192) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 7305586274501646270484) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 123152416637018) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 738671705165299720) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 693636808134836246) (lf 3506491) (lf 3506491))) (node (node (lf 6778298373) (lf 105565330604086) (lf 6778298373) (lf 6778298373)) (node (lf 58829979639883) (lf 1103472078054785036) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 101166478606344) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 747682203089240090) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 972878684917268506) (lf 1597575)) (node (lf 8486322024707295297670) (lf 13422510152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285802430476) (lf 1103472078591655956) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040911023) (lf 891817184522125320) (lf 16040911023) (lf 16040911023))) (node (node (lf 253969) (lf 15033171979) (lf 999900283352629284) (lf 253969)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 5973368903) (lf 1130494776941264932) (lf 5973368903) (lf 5973368903)) (node (lf 2089211) (lf 882782497342226444) (lf 2089211) (lf 2089211))) (node (node (lf 116558702747794) (lf 116555346771979) (lf 972888582535184458) (lf 116558702747794)) (node (lf 1564735) (lf 954873078205808712) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 1130514569895690302) (lf 761885) (lf 761885)) (node (lf 3440925) (lf 882786895388737556) (lf 3440925) (lf 3440925))) (node (node (lf 2214846491) (lf 864776896402423836) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1144037459111002208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 882787994900283400) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 828752501456273430) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 972868784883023904) (lf 2483200005)) (node (lf 24741897609229) (lf 15435874394) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1103472078725873686) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 936859778536783880) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 94564040146951) (lf 972878685722574886) (lf 1302663)) (node (lf 100067571941522) (lf 8412616117599299239990) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901717) (lf 1130500274633703462) (lf 8120901717) (lf 8120901717)) (node (lf 69826975096895) (lf 828755799320117260) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5972877333) (lf 136348770959450) (lf 8191327250706466537534) (lf 5972877333)) (node (lf 1144019871287656606) (lf 8486529204579442917448) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862815) (lf 1130517869235929162) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459926) (lf 1008892084881145884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035941177349128326) (lf 134701180551176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 999883785980035080) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 7969786155846221561878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 122058139484192) (lf 1368199)) (node (lf 103915728511117) (lf 16643981418) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 1130525562327777302) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1008906381418037302) (lf 7453376411968333201450) (lf 5436219409)) (node (lf 135802505339063) (lf 9371972910223507357750) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 1130511270018580522) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 7674728317161321299980) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 8191327260602071187536) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 9150593983432754987092) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212121) (lf 747674506507681800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 7674728321559367811092) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 9372062967922403770396) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 134704133701640) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030211084363) (lf 909817289648668680) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 8781532967083465801750) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1946296333) (lf 1144000076588236828) (lf 1071967769371164704) (lf 1946296333)) (node (lf 4228243499) (lf 8265042159511796252716) (lf 4228243499) (lf 4228243499)) (node (lf 12544200348022960848916) (lf 137999715434528) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114800375) (lf 6051225687487578062860) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 109960223211592) (lf 891817192172601406) (lf 12013723795)) (node (lf 136902151184567) (lf 1026926274868363328) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 1130525564072607792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 8191029990041315360788) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 126454307012636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161633475) (lf 125351439925338) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 101165002031112) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624688778) (lf 1130496974353940492) (lf 13624688778) (lf 13624688778)) (node (lf 893029) (lf 972870983906312200) (lf 893029) (lf 893029)) (node (lf 3539307) (lf 882790193923620890) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p37461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4374870e8dcb1cdc39f86d90dca1bcc3ca9282a5571c2405652a9815a1c1438486d90dc21bcc3c99283a506019a953c8150f254a9612a8232a547016402d8cc8a543073c11b529f83aa083a94ec07307f94a6e354869f0cb2193417c836106794a6634f854aa52f483c1498027046d4a5602c820d2472073c66c9293852608da948c42f08664a3e67b91b319e94a262f4836909fa0fe2936d1b31a750276922809d24da4a22945cc71236631d293dc421246949de04582a10dfa49d64138752a4db4964104829700be1aa4353869f05b60cf41a28217068e02e4063819d037a06d401581cf03b2065c200927524da32146348c03194e336467f8cf702e213f411f898aa4db015c651926d24ee08ec11e8bf8a4db015c9364ca38d521a9c0cb8bff1946319c6418ce519d609040b884fd131549d60dc80b9041249d4622409d852e017c04e81d924f64a2694481b925154a3640a8708a517312c5e6814119114a2614b86a90d3e486a3acc6e50eb14a1e9428c79035e30ea942c1a70356317a941c00507654a062f48c56a4ff01b40378c66a4f3037c06b8be0a4e3076402381fe813b0a5c354869f013a0d041a282db06c149ae63381a7188902760dc809d188231fc0a08bc0813b06e404e8c85188e05045e4409da48a0a5c039926b24e249e40e981b5037206f40ce80c70d521a94134805f047649ec93f8073013a036c93b83fd192549fe140806f24fe1d4436c87051896345402b8435015949fe14082a2a4fb0a5c02f927b85b6085a93cc29700be085c16d8cda8e33200438c5277850201bc21785e9153208bc3a186dd0e0e02b406d8c6309fa326a93ac027249200ac06381bd037210046238c411876315c62f823b0bd213f454c52718d521a9414b807324d609a493852738d521a7c059921aa4e3005c03986a50c7a038c04a526f8d3e27c44fa860d13dd49b6140806f19ee32cc6498d430476036c21a9234a4d7078411b52698d3e0d5416d833ca4cf0b241a3925ea4cb46ac150526384ee016434f80ad246a1c241a386e1067a1cec164820ca4c301cc049525f854246ac106525d904a1cda92dc8270e2d496635486a524af09b413880770526494a92ac27124a7076c11b52518882152a927c8250f1d492e4138706a48b491468b5231815a48c4392416780ea059a914c6590c9a017402f82f92451491692280c12495493605982b8a48b4914925cc9d17d649340dc924aa49b1a7c1a282dd249705046305249836a483a922c0c5248a32745f58147028230e4630924781ea04c2922c2dd18c232740a08beaa48720e4404420980ee08228cdc07923354906372873ea47f20ec3fcc82d0ff148f616e8130a4771cfc05686e50e19082614982328403080400b8208a46f01d491b40a5814e029491cc1d5041948de07e816aa46b0a84919c0ad0ea248c64128704a45f0114048522d886210b4915cd3d23663512914c69f017e03041a252278d3e489605980b50689488e02f82972443076410b521f8922048290ec05f052e076410c521b86c20d0290cc66b0d8a45de8bb868ea42f01841b883baa42b006401581fea42719cc908c6c50de320dc378882990521a8a907c07502d545e6222854a867f19ac8bc433d867e031419e520d8d3e0a6c314920b818e0d023b6c61b0da11bbe377876ca4130c443b786f1102e1a428efd1df0edd481e0f181e50cc1481623d87b90d261bb63768820a3b7145c8ed52038a3207142ac520182b205ea8ffc66b0d8d473e8e7876ea3fb0b0c8fdc8190ebb20b43ae51f990321a4a375c6eb10361a3a8fbc81b0dd61e141a551f5902e1a4a8f9c679075a12c28f8c1bd068247be0648548a3db1a0c33182ff0d3947ae0ee802ca3d319dc36351e783960d323c0c7810ecf20e43b351e58aae1ecc41687dca3c7071c1a6475f8ebe0d343758784a3c320dc8efc8390eb5477616181df8d46077c3af51db88a2155a8ecc12d05a1203640686448f6b20743da47c78f8e20e438e51d78d3e19fc36847138dda1c4a8eac3550c7a1ac434d856ea3a71f3c3f18776a3a320e43e351cf9072205a3b5c6eb0ed60b423dec8390f791c7e38f91cd903a1d7a8e5c2b7055e032a8e4c62b0d6d160e01380290b05471e33e84c7238b04b425951c386321ada8e0c291046146fe34791bd8aae206c40e87dea37712f48dcc46308f146de00a8029073546d602683a2a36701e421f8379080146c607a811aa35f046c0138204a35b0a8c8d5c737104a1d428d4c0b3016e150a8d3c69f234b0c5c35b51a380c20eda8d0c3b90b7716cc2dd8660a33f1a8c3f481df903a20ba0eec1dd03be19828cec061087e0eda8cdc4410801466633f8540a32f1124065519581f611d23e9c8250fa5464e331867f0d39464641287aaa31f158435b518d97ba13f45f443fb80f20dcc1fd4545887201841ec8371077115062a280c70a810fee21b83faa3171a8c1a5882b105a1e0a8c4c67109be1a4a8c3c31b0d6d461628883f50bf614048c1c6a30f8e460641c8828a2ff0a54119517d90321f9e41687e6a2f714441fa8506a2f31a443629177902e45d641c8836a2e719bc266869282cb04140b251718ce21a4a8b7c47108e600b28b6c321061d45ae0f08291043d45a6286852b08ce14028b3c4c308a245828b2c4c509922bb28b1cb0d09862bca8b0c3ad07ad) (ReplayFast.packedGroup 6 0x1a8c40c882d10554cee0cd8168a46348c40e6533990021c2a99bd337187a05345db5337828a050c5de4c9998ba32640a08be4a66b1a6c183533380ba4cc607a8134a65f119426c850f24091bb637687b8a65b1a7c1aa833ca65719ac348532790761f2641687c89037207440d53238e1a02b298ecc6d246e313298cc69f14c21aa4353931d063e0c8c1938a17140a0d6c17f8a5f0cd64c8c98c932705861d943c588230d2612e426f84e11496289c994c4590add4c9e35486a7021204340a38981032a48dc5db5319a6324c968fd931aa6471a7c530931d064e2814354831f0646285c1ad82ff14be19ac52086a718c648dc61e9325183a0b0c07b8765241e1e2c0db882319361a4c29684b926454c9609e8bbca64715a452553218a9610ec2b7531fa46e31aa98eca410d3e298433a85350d8e20ec416877106211ece41687b2a63704ec161531985fe297c33581430d254c5e2008d1ea62b08dc66e5313868e2b9a988c69f155a0c8c53a4b1b86aa31aa573c69f15ce0c841938b1a95cf1a7c573832315694c3e33a85310d8d4bae68f842f1a514b6603a92d8a5c706d41a252d9846a08cc01380c5241d48de0d99236a41301d407b818302d122060a0813d183920de41c883723fd029618f869f014a491413d89f513d227c4442888125d6184c4f9866b2412056c9679232a537319c2f48c74a43746345dd40a5a5361a7c14d80a50d520a7c90d453982b614e463c529b8536029414f869f018e06e40de8629253617146848d15095a312a958c43d019549be13a8277197948be67584ad19c1328e1b4800e90e710c421692d88a6f1a7c0dc82dd0689029614f80a510e60a6c34f8537194606d41a2923705b64b8a651c9e90d521a9c0ca896f02b21a7c6328bbb18c60b6c0a08345037230ea3b7c0f7249114de14f80a510e64b3c0848881110a27a434f89f50c160c7c16187650eb61e2c41c88430ede0c3c188827502b648cc29b86c882c302cc05c922e814b02949378209259e058400a924924fe48f4651526382762eca0b0c16124c648f602e81b92479498e1048161249249fc93792cf014a328e6519262a4f71a7c932d27b0c51498e5e291ad8dc2320a651c29b04ee016434f81d524c61084314859f235a4a7a0b0d26f05364b3c052827704160164104869f004e0084014930f0166031c0de86290802167c0b081b5012249fc0ff8ca313d227c491983f7256105860108029018e100413b820b00b2058493f89e913e248cc1fb9264a61f00a4010926f05364b3c052827704160164104869f06820d1c4f489f1110a48d421083f70c5210042cf9265a5623392052d26f053609dc104869f033a027c983834506820b241a3926501494c36200930b886e18f2984cc930342315a937c9f125be491413b820b00b2082432a864d260e17a493752c7a58e30ec0cf8c3ca60f0674641819f0342319c91b8c44a4df49bc2cf93058b9246cc95852df853e4b7a97fc22f015a492c3a152f9837a152a96fd2f9248a21cc97492df25fe10bc2199296a5ff491443992e925f24b7c06d92ff178a01bc36c52ff80ee0a4c11982370472009c0e7924924c601b45dd52df81b64b7c03b8293046608dc92c801d004e00ac92492ff25f601b40a08c3aa5ff1084214842f086a100469f8d4301c606f406552dfa5fe4b7c210842f25a24c0e0a08c56a60333948d98ce0a5ff01bc37052df81b61b64370c14118891b6602c827b015a1c24370873b0e0a1b643a892dea5f321cc02c924504f6027432a864d259e4be464991b30b92323c21985a91152296497d8c8325fb08a491952f980b209ec038842f015a1c1438486d90dc21d4439d92f919064bee03b8293046608dc11c81cf24c54be602c827b25bf1a7c96f9238a5ef07542d48212a5eb016491c82110b523382979d28d24714bc640a873aa5df3114611813d17894bb606b80d3175d4bae2e7926ea5d306e4973c2dd25b54b9640a86f6a5b7017409b529797ba46cc5ec4873a48a09ec04e869f25ce4a5c972805d03720b7419e8345068e02ec0648293197a04c491b8c651902067c96d86a90d4e1a7c01480f5080230840ca8ccb02de17a443989c5015a13f43828cd30db2151c392854d03994a5e034806d00de319465e81b5252d4b9e06b8bc2a5cb0274971cc43190205045e152e18bd2332a96fc2c9067a4b761a382a6a5b710bc21992d9999646cc66452d78582477c18852d590721dba93cc0d701a649e494e8baea5a7031c1a252d180f20ff2967c0db01ae2ef2966c2c1259747ec34852c980e60252963c1a1034e318a93ac74324ea0a8a962cccb0b5234ca37ec8270df948ce91982a2a5870b2491c52c198ca31d42d491b318e1460632286a323022022378c6f10d8d4afe69b92b31a914af62c592438c8a490c3f252bb808e024295cc071257201640dc92b319d61a7c0d592bb015a48d438483470dc20cf439d82c904214aee0dc92b319d613f40d5807100b21b7405692b981ae2f1236ec23900e2016434f87070e121b7437087170e76084410782c90012489c1a2815f017605b4044809717fd4ade39c92b5904e1d0a946d28d0e754ace2229298a563332c5ee929f01ae46b2957c705104a1bea956c04901291e3e01886e500ce083c379800d0db21e3c1d9529d886e4a72941c42f086634ca3cac7970dd3)) (q (ReplayFast.packedGroup 6 0x1aa414f835d15ce4f04630860f27dd2ad606280b9039e075411b8c448e6f015403181bb037a313446a8c3b188630f406a8ab505061cdc4128751276e0a9c9d253b78376018c46a8c3b037a313439f87d70e064ec69d8830d18894ec646a81bb187601b461e80d5018a02e4119938704724d745f84ab580da0a0c0ce80c7018a02e49db873f0e6e1f5c412870d0ea202b41868c45046e08cc015823908020a8462b8c47085e108c9d84063818a1964326812702824f5c9f68063063e0bf49fb93e7019e4fec55a93ff97ea4e1c9fec30d19054fee18f812711aa06fa9f3c31f024e23540df819d05960a0c9fb806d00aa2ad49e1873f0fae1c340569361085e10cc9d74ab585964fdc18f86a906ba2ac49f38ab4a7f346ac10853f791aa318a031c14100c6322a9fac5e919b94fbe142805501ae4ed29e0c277018e031434f86290b3e083c8d5d1ab054d018e0a093f119364fb49eb88d518c6018c9e0827704fa321464182b304114f0646a8c6300da067406380c50172015434f8c8906aa321406b93ef193a18a42cf82a70eaa205439d820f253e4f029f9c23719054fbe642843525f61b6464153ed828223549f693f127de318a9f8c1bd19154fbe0a093ed19360d1c0318c8aa6db0ee41e080668e3720b4405864480c74f5c0a080c50d3e0cf416493ef1926018c13b827d050a32146418c9d270e2fd431984091929018e02a80f127de324c27e842d00da049c0ce80c7017e4f0c39f87d70e1a1b8c38d80ad02be4b3c06c8063193212b40b68c95191e4db41ef81d1076e0d8c00753efa36612b464753eda7ae049c32c864d063e0b2c17e93eaa6a7022c9a9873ea7d71a7c1918a08a7d30c3467553e78506049c64c806d0d3e4f9c64793e927b632529f4c19d00aa1a7c06c83cb084a02b438288250a821eac2a68452a7cf46cc1fa8c92a7730c849dc4ab18d3e2ac41938b06a7cb012c08d53e385660d729f0c30d19794f769728754a62b031405c81cf03aa4c529edc5630a814f460b781711856301c0228092a6bb00c49ae53bb8b3e18a29aec17101154cee67693731975307606380b907f9235646a93bb27ae4eec06380c501721a7c9bc93db18fe4f5460e4c7f80de01c42569300983b4de49dd8c1d0282320a60ed3bb036a48dc0ce80b900aa4f449ae814119164f7460e827f006203dc05681690e0a05b441286fb011608e411f933b18fd4f4606a92cf019e4f4464253df84fe09d467953dd97ea482460e53d182a64c6406a80d9192a2fd494e93d119254cee0ec933b03fd4f6e9dd81b7277d4f6606380c50d3e10ac2178d3b1aa617162e28628a7af050464053d5885a10d4218922d0c5217141fe8d32a7a70a1c67653d18bd218cc64e53cf86920a9a9e6c1411925488606280bf24414f2e1e383b2a793167c10c53c78aaa114a9ddd23711aa310c9bc8c4502a64c6406380b9275a31842f483fd18ad4eb606380c50d3e4e9e2dc862891ab06dc0da9237033a031402a93a7277630f46268c5f01aa0a0c9d488d5275a02b438488150e764ede06280b9247208349508c4491ab48dc0da93bb189a0a0c61e80d5274e1964326820b05fa0154354835d188e0d2446a93b6a78b03549678c84a787031405c9239041a4f069508c82a77706dc9dd93bf8282326a9dec43524594eee9d39237036a1964326820b05fa1a7c9dd853514114a369468210a7774e9c91b81b50cb2193410582fd13f94ee634f832315ad4ebe64991b3191d1dee400877aa74f4e9c0da923700aa1aa434f8c3d189a035414193af06ba4e941a493b7064e23f29dbd237187a06d46268349036e317c9d4819d276b02b49d9c705104a1d4415353afa46e06dc62f93a9036a31341418c3d01aa054c98c819d018e031405c8055275a02b438288250df64ebc5f8803126ba306407b816902da022c11c83fd25b2315c62284090bd24ec662c863318c14ebe91b8c3d2412051c60c53ad80de01ac62293aba70e2fc29d4c42d0862315c8d98c52a74f06d4165814119154e9667982cb188d4e8e34f828d25c5492e00780ad24961b6a9d0c7d70e8d4e7e32c864d028e05046148c4b01ea0174099813503720bd2653cca719b2494e03b9252a73b0b74996539b984633ac9ccc0f527294dce0ed9372a72f017409a539580ba06ec0995393861a33b29c8c1db04d94e3e1448cbca71b18c465f538b81ea48f23cbc77f0f2d4e2617e8306a70f01cc1278232a70b0fa42785383a65647ee8fd82c0a55f4abc0565381808e09540ed81fea6ff1c1c0565191815a114c8c88704a6fb33649bdc30d19e54de603b934aa6ef4d3c1a7537581c20ae29b9c077049608d29aec13d26b94cde1aa82fca4fb076493e4c99a66e32629b8c05d037204c29b7c68d06154db606a80cf190a31fc95d8bf4a6d71434233852b0a054da62958b94a6cf1a7c0da828d06814d9690780f703354cee03a86a90d4e0054025804726754d8e191834aa6c318c464e4771905a1dc29afd20f01ee48dc4408c1926bb051c61e535b85861d943c5882326554d6634d830aa6af018421c8371076d4d563a393538fae1c0a9a8c3e107794aee03980e104ba4aea9a7c81b0f091ba637487aea5af0c8c96b534d85b60d729a5c1e1052208da9a4c81926554d1e086811313754d162a68540a6871f5c37153418516085a99fc691267b) (q (ReplayFast.packedGroup 6 0xb348c05283a366350a39bc06326f2337446a927f018e02e402a803503a6003c11783630bd24c5a09ac8d500c64de493f819d018a02fc02a86a90d4a04d4439809d0c7a0d743748737047209a413681d9253a08642de8ca7246a0d24938c1412441329e9418d3d0856351239bc8d500c64de493f819d00aa05040a39221266a329c938823b0e6d4cd69cd8c44a4e308f465352219a4e06ec6264ca78d3e0d241869311246a29e43098c7a983b1c14056473780c630740dd8cb90e6e3452620d29d1a3d30760a08bf124e2310209ac063018e031405c869f27aa14a446a806326f249fc0ce80c5017e0154439809d037e1ba40568705104a1d449bc8135279e076410b82e11a0921ce9d680628e6f0b8491046e9a7be09e466e4135815a48cc38288250ea24f3c66e823b1955018e46a819d018a02e402a8737183a06e4653806318ca32046628cd310e601b406a8135197e0d2491a823904664f8209ac6310269018e06281350e6e02e402a80630dd2326c06a863119fe0d249e081cf03aa08dc67546e9994e031c062869f026a18a42cf88d5033a02e402a86e918c603549169315046e00ac0e78401276e01c463a5315a4fe319c945c1d5276d48b6216843125151ba665380c7018a1a7c09a86290b3e067402a806d0dd248b498a93b7085a10c49d7531581ae03646428633192948b606280b9039e07549f946e981aa01b40318ca7026a067402a8631245a1ba4936c0ad06924eca916c0c7018a1a7c31480b9085a10c468b83492782073c0ea82372601345e2db8cf48dd3235409a926d00da182c9168ca7033a01543748d16a4db18c4634522da6c2321268bc0c70d3e031409a86290c6216dc3178cf519f615541e5845280c7329c06380c50d3e04d4314859f183a06e439b8063033a015498e8c8b262a349c03680d5276e10b42188d1f2366346a653c135183a06e4653828304ee18c46794ca7826a30740dc8cc504f24e3209acc1d037204d40b9c173050a0a1c662417399aa0a0c6944135a75230740dc873711aa067406280b900aa04d466a8c7b193a34a46a9922d00da02b438488150e7605cc6768237039e08340a682c91a2e4cd46a8417391aa0c3463d4135a75230740dc873711aa04d46698d2718f205cc9f448fda4da350a0b9c8d518f201b40ce80c7018a02fc05c8055046e00ac0e781db080232e46a18035085e4edc056859f0b521c1469d882526b904d69d48c1d0372067402a86a90d3e10d409a835d02e623f403680ad0e1220543c993b1194e32046628ccb197e4db636093c2994f4db435481b906ba031405c869f039e074498a8237194e1b046418ce527870d2427e8b06a6db10d40ce805500da02b438488150e761aa40dc835d276e08342d482c927961b049b693c3192613f49dc53cb8b3e031c06280bf0172346c66e823700560efa9b6c6c127860d249b693b8a78701b421a869f160e4fbc9b6c4fd19ed23f63548c1d03720d7421a88d5033a1a7c6328c6d18c631a4360834911fa4fba0b9cc1d037204d421a88d5033a01bc0b98c6518da318c634834927dd04d621a93a911aa067406380b900aa04d498c8c6526da49fc633929b015a17a48d984010e124b04638836306e62054637879327954db646a819d018e031405f80b900aa08dc9c3802b039e2fcc0358031015a4edc382859f0b522094638935d8de64db209ac435275230740ce80c5017e02e402a806d015a1c2440a873b02e64d746408c83046e009c9e182c902694d7621a93a9033a015403680ad0e1220543c9817327621c2c40087d50e0a209437d8c1d0372031405c93ed0d824f5c27e8ce504664e1c11c935d18194fb603680c501723374119938704724d7460353d7833a14ec2aa93d727cf18ec67353d791aa031435486a70d3e4e1c0cb81c513914ec606380c5017201541f7840100560d8c1b9823719be32f49d8930082e710d49d4819d00aa01b40568707104e1e843a18717183a06e406380b907fa05ca9d8c5a9279505ce0368435033a1a7c9d5830d198a4c5468f84fd0bd208bc5c683f90d7605ca9d5c30d19154ea660e81b911aa031406a80d7019e318c64593ff1909307639b806311aa067406280b900aa30ec6218c5f00da2ad49d48c1d188a08dc01593b118c20a149eb93b701ae033c9d58c46a7af031c05f859f0b520efc62953b180c6235461d873718be02e406380c5183a311411b802b0802315c27e8c4327522ad4036819d00aa1a9c34f86290b3e4ec49db8277188e18cc61e8c590ad6155451d53b7a476083a60ec0630e6e317c9d48c43156a235461d806d033a031c06280550d3e09f460e8c610c52167c107873f0fae1c3405693b181ae0364623863318b130760318c4304fa1cdc62f93a9156a235461d806d033a015434f8c1d18ae13f42f48b8d0d7630f406a80ad0e0e209c38b87430f4208bc1fc81738c06002c1b6836f230205cc0af473780c606ec62181bd189a30f432c864d05fa1cdc98993b9156a235461d806d050603540ce80c700aa4ec439f87d70e1a02b41fb92d118ad4ec6141832104191cde03181bb18862ad446a8c3b00da06f46268283187a035432c864d05fa067406380c500aa1a7c39b820f0b3e4edc3148c4718c216a462991b318ae10bc0568705104a1bec9d853b7956a235461d806d187a0354626819d00aa) (ReplayFast.packedGroup 6 0x364a04940b19ca0c3468f8297051a503666586d919ed502e35282890c79502627e8d3f01b205746a293bd035601b403180550d3e50249ae8ce5050202b438488150e76502c1868d1f068a328e1768ca2a8170a04031869f19960c3468f83450592501a9aec05500ee4d2c11b8ccb003a00ac0e781db050a32cc05680350e0a4edc412859f26ba4b12a04c4fd1a7e03640ae8d45277a06ac036806300aa1a7c22583a5280a339414080ad0e12205439d830d0f5e0d14164940719960b6c686540780aa48e2a02c0c3017a057427e8d45277a06ac036806300aa1a7c9a582371996009c0e78285015a1c2440a873b041a0b24098834527820b2c68f5403833e326a9ffc42300aa0da49ff540180aa4ffe1e583b2a35746ac91c53fb86aa3452956c23925594fde02a934b046e334c0ed828311aa32e2601c0d7019e300a09ac13501594fce1e392a8a7e3472c1aa9228a7db01dc11b801d0d521a9403b8233046e032c0ed93eca793109c06c9303879614ac229415d82ba4f2498153ef803e032a9e4d3b127914f3611d80a4a79313f40ae8ca3a79a4f020aec15d02b601749e48ca31a4e0a6c29b8d14a7b310246094ca380da018c35486a5061a33ac03b934b052a08cc9f0823719a6350c0e781db050632e401a8ca31a9210f49f74ca380aa1a7c06c8423276e02b42cf87070c52209c22386db194634ea9e4c4fd00ba4f249d88d1f053614dc68653c989fa056c03680630d521a9418693c9037e01dc9a58295046608dc0e781db27c234cc9ec843927df032c31993ed81c609c29f0c077052a08dc015844308014f6602a869f1a6634fc665844701b2109c141862927af167c9db53c9861a056c317843109fa01b49d893ab80aa339469f807726960a5406c93aaa76301e422183fca75708dc1e58ccb03b60a0c65988d5815a00d409ac70925ca019a031c8d5026a035c06780d900c631a45f98c77253a18cc9d852718b7a0ef2625c5c519ea18cc69b4c419aa612b4630487398264a746a446e19a4e348460384fd188105866758bff19ce13f494e8ce480c704d406b80d500c632140b092691911058609a80d500c64de49d58c82826b018c46a80c7018a058409a8c71236617149d841358dc249c409a46e18dc204d60319379189621cc06280c702c24efc9228281026a31469348cda989721cc031813502c2312c62888d526f249fc0ce8055015a4f2493481b90e6d4f469bc8cdaa7931c2c40087d50e0e209c3d0871724fe067406380b32792057c00593d1061a346c69491b3275a347a9e8c70b10021f5466e8ce1190633ac67686c10a7615342aa855319ce33a41ef845ea793067405980b902da4f2418693d119154f2666e8c8319d633b436081c50a751c3e38780aca783317c27e8c56a77f4efc13f82811a36171469453bfa6f2337467085c52735314662886e124e306f4294830d24e11b8603193790dc2320a9c6cce1061a346a1dbc3c1076d4cd6980842f19d94a269cd938c98a331449449303a77e317a944cc5109fa4a248d9930319254a260b09221991e05046294c5180c605849bc81bf03720c343d74c4b818e031462593bd1a764f649414c4b8b8a18cc69d84271a6d1ebe68d8d27236613f468f41bfa60213f4675416191aa018c9bc927f033a015443987af02c231ec63393c9050202b20b0c16124424f043d7887311aa018c9bc927f033a01546289289015a4f5c0df8c4b24894a2691093c1026a2354031937924fe067438388270e2e057c07893351899314691093c10f5e21cc46a806326f249fc0ce805518a202b494493d7837a4e3666e82811a514a26031937911aa06fc9228281235931469e08c510a5206f4938d27127e13146910813500c623540df92691912050491087af00c6031c06280bf0172317c27e8c5708024e341b98c50a4434f043d7887311aa018c9bc927f033a015409381b9244233746948281015a1c1c41387a127ae4a2468f53d791aa018c9bc927f0f5e067402a93c110e634a466e8281015a031c06280bf01724aee200938d06e634620b0c15502c1312e14093d282c305840dc813500c649a439bcc890282312a0b0c16d27821ebc439813511aa018c9bc927f033a015466e8d2919160a040b78171015a30ac6038707257605844138cab04721b6c3a18736a7831ebc43988d500c64de493f819d00aa4e6c05693c127914f5618693d3988a12b467553c98f5e21cc03188d5018e031405f80b9276210049c6837318dd4f069e088d500c64de493f87af033a0154439939b015a1c2c40087d5061a33b46738c8327921b8467586c10aaa14ea9e5c49109e94f260319379018e02e464186e119d613f41fe8ce4a7870c34641816f18454f0631d8134a76712b462b53b180c64de446a93afa6324a6c63d53ad8bd20fe2049c0b30172024a370c06326f206ec37053a98d3e1b0427e89c8a73709fc9e9538d8e1220543c98363005601541e393c907651ebe439806326f223542198c7b19da49141868d288f5b1eb43d788150efe1e4c38783b3015a0d8c1b4827f080233928c8c55523214d169a28452a6c349a468a5335a4d2312a09ac063026a4cd467993ad0139171634f85c4a66b235409a8c6900c64de41868cd8826b018c9d68134a62f4b4469952a980aa4aa209ac8d500c604d404e93791916320c1868c62859b)))) (q (q (ReplayFast.packedGroup 6 0x18c928421182ba018c1218ca3182a0a1c0d4815d00da018c02a869f015a1c1441287ab04224de46988cb1a6f21a7c6588cb380c64a62658c43b19ce0f2c9a24211982a0a1c0d4815d1aa2055c108815d035201b41438055015a018c34f8cb100ee018c34f8233047245e438288250ea20a1c1518cf4842301dc143806d035201540568709102a1cec03183a51966332c962820f0422073c16482cb046e315c0608136996701b402a80ad00c61a7c1b486e117f232c6064854a97f301dc38388270db61c1441286f300da015411b8017004e073c0ed8c9f006a003c03380ed079a0f1c6108cd1243e331a370c07700aa018c34f85a90a96032411b81cf276d055e03b806d00aa02b40ae806305124dcc29c8233046e08e40e78157256634cc38388270db61c1441286fb00da01546588c0b006a1b820abc06d00aa02b438388270db61c1441286fb17f200d43d78ccb17f60da40ab47af80aa1eba5fcc707104e1b6c38288250df601b402a8cb317f20da4018815782ae022a6a8c28700da06a402a80ad0e1220543c980630d3e339465e8cbb1a6345e46704cbb80c61a7c2d493ff19ce32e621d854a982b05741218063182a328e9598ca6982b33b403b934b063e05cc0d4806d00c6015434f80ad0e0a20943798c1522f234f260ac0630d3e30541e683cb1aa2353421d85630a8d305603b806300aa1a7c0338031006a152c60a8cbb01924a92098c709102a1cec67680772696335418f817300c6015499d828903a208dc106801d004e0b24165813118c1323e6098d33084618bc69b4c13885610943178d3e980709e41418cbe90e71a7c14a85b70c511b6602a8cc919c201dc14a8237039e083a121c69f00c605820dfc62f27550586224854a82bb05740df8243236634ec0b086d9061a349ca0185a79aa6169c140843300da01540ea87af8b524eda36cc0cf01b221ca0b0c15d037e354c12191b31a7610cc03c806d19d64d2c66982850b5205842d18d2703521b620b0c1bf19d6090c06b8161051233fa36cc6d923664aa469d46d9a36634ec1e383cb1a620fec6a44243837e090c06b8cff01b218ec6a4453985124e1a121c15d037e354c6a1842f0486349c2d18ceb0bd214e42d3ccd326c2027229cc15d037e354c2d18ceb00da054c34f85a719fe298429c86d88b4f018c34f828d27f60d022d1c06d00c6015434f807726960a4c6698237068a0a140e782c9041a1cfc3eb870d280602b2121c1bf04864de49f44243837e4fa40df8cd302ba354c217806d0352015414380ad09f213fc3d78cff00ee0a1c9198239046a073c0ed93b71972169c2d1824323011ebe03b8707104e1b6c38288250df606fc036805505124e1c1198237182608e40e780310dc3022c1f9815782ae003a0dfc15d00c6328c0df8c03061a1ebc06a80cf01b21b8414b940501391ebe0df815d1946300c1868d29050201e49de81ab00da01540568705104a1eac647809d0f5e4c0ca0a8d20991f05749de81bf1946300c1868c8f1a51351603c8d44991f018c14593ef00da06ac1408159191e34849348d10991f0a2c02a80ad0e0a209439291b300c64f246474d459a8a5002601cca32812328c03193f301aa035c06c8c03280b4fbc64a53f3837e05749f98d290502328c8d98079277a06ac0368055015a1c2440a873b280a502ca09940f282b10dc1fe5413a77a01b40d58d2905024f2602a80ad0e0a20943d593c8a81734a468d8cc90db233d2a02c15d277a01b40d581bf27e634a41408055015a1c2440a873b194646cc03193ef281614d4a02540da78e3202a02c06d03560a0402a80ad02b25014a0654119a360d041aa8d08a817503c69b54058e0a20943928063280a323ea058555191d5036031869f198a50341a054058e1a1f5c401828128094fbe03c93eea81f0a0403180550d3e333c69081d50b520d141648212a8171a7c68d8341068e073464753f3861a06fa9f7c43701ca4fbc2004d4586c60ffa0dfc0630d3e06fc6a2937919ba0a5c1a282ed235935160ae81bf1a52328c03c93bd035601b4a058d45019209cc149828908021ebc6628cf306e616a406b93f31a313516a058d45194550361aa8cc29a8b01e46a24d29a48a34a2a05c1bf194646cc66e922f1946502603c9408a45f48bc622853719b506fe6518079037e502606483fc9807300c94e8cfaa6a31a9431e41bf994605740b081bf19ef4de49de806d035601549cd80ad0e1a1f5c4018ced0d8218642cf805f00f233dc10c416180f2018c06680d7019e03640b08237003a032c21b8cfb270e30420dfc15d194601e49a88d450d8205749de806d03560c7c0b98055015a1c343eb8803037e32f4a02c5a90c314d4603c8ced1a8b08dc67bc02b07fd328e27e815d277a06ac0368d45194633dc67293511a3e0a5c146940b28194d4627e940519ef05749de806d0356328c139805509fa0a2467b80d701764d2c6a282931a3e1b0406480c12812503c2cf93512589503e056870d0fae200c30c540b81aa324aa02c30d19c9328e0ae84fd1a8a5014672828128124ef40d5806d00aa328c05680d70c7633da651c15d09fa3514a028ce50502018c34f8709102a1cec1868d1f068a0b24a038ca3199550160ae84fd1a8a4ef40d5806d281650149ae540b81ae033c67b9387181950260ae84fd1a8a4ef40d5806d1a7e) (q (ReplayFast.packedGroup 6 0xc342aa8c8299ef00140318cf70352069c6988c4c99ef00149bc86312512055c0368055015a33dc38388270f4235446938d290882347c1b493d69aa300149bc8631251201b402a80ad19ee0c34658d37919d61c1441287ab196133de318800500c633dc6a88d319a6234126a8c4ad189933de22683a50a52112c1868005051633da698c05f05c24d0401381389a2306a40d58d268653113435385550ad61a7c5bd8b7704560ca466e415b8e1220543c993ff2802056c68f4cd18c6634422d1c5a319d53226031869f051a0d041aa8c88800b018c34f8005051a0d041aa939f19112fee94680ac960309f491c43b78a3e46020dfc07727ea24e2002c005037e18ec69041bf82ae018c34f81bf0842152c1db479188424b4465343b7884218c49de8d53086610bc94193f8837f06fc0028cb302ae1954326869f017a032421d84450892110460a8d31199e34fc2e485a9170a2e242f483231aa22c041598232837f00140ab80630d3e1e4431881bf19a6333c66a86c101ca25044a280cb061a4e3a0dfc1a900da015400287910c6205cc0568bfb037e0c348d983a500c206a40368063076e3344980828926b90ede6a48ceb01ca0eda668c06102ae018c34f86c1128a3344065828927cd33460a986a90d4e03940708c11192a065c619c17127512fee0ab80630caa193434f85c927f24d842d4893317120c3436093d919d51e460d4800500da015405e80c90c6205cc0568705104a1bec3c8938708720c346738c11046e08cc0188017004e08e4045810d02da046c619479182ae1954326869f074a17243c88cd3199e33545fac6c1171212841d68cd107d62cd23c8c1a900da01540568709102a1cec06480bd02ae1a7c0df85a917120c3419386c119d64a8410941bf835201b402a93610159001600281bf084232ca0dfc1bf198a0014031869f0a96055c03684450892110468d8d291a3e16a41b493ff27ae1e445bac8270f4106fe0df84250852108c318922a837f0014031869f037e152a1dbc0770512032a0dfc1a9000a055c0368055088a11242208173015a1c1c41387a1037e33246658cd506d22fea0dfc441088a06fc1e58b74837f1124222844116ea0c3403681a900aa02b409885a9255100160ab806d00aa06fc5fa93c92786349c68d81ab00c246cc68f863102e634a405687050e0e209441386f30f424f5c1b183b700094f26213842311f94f0e5fa81bf02ae018c318817327f246cc03681a900aa02b49e1830d0e1620043ea81a902ae4f2409853c3861a46cc030870b10021f540d4815700c61a7c09893c30d8214ec59a855127b24c0467483db0806337a9fcc69f1a7634f43608941061a33849ecc28927b14fce02a80ad0e0a2094379806700064eda9ecc07704664f5615a80ca97eb06fc0ab806d00aa1a7c2108bf51a4e346c0d591b3088e347c0b98d29015a1c1c41387430f424f5c006836d06de4f5466e85e9171a08bc35d8603080a46029ebd3ad19ba4f562048539180d302e027839c97eb10840df815700da01540d48bf502e602b438588010faa4e1c8d98c0b26c20c349e4d3c30d82114429d53c39a8633ac29c93d8981746cc38388270f42055c34f93c326c2302c0d48421019202f40ab806d27ee350c9d68ceaa7871c1441286f3000b01540028066a70f055c34f8d3b1a7a302e3608a4497eb110c2238b759a6610246058539061a33820dfc15700da015432a864d0d3e0e9421283cb0c6205cc2e481bf1a4e331469481ab17e906fe0df863102e61094036805503522dd40564bfba75a102465e853917f52dd61d286310e1220543c98707104e1c5c38288250f5606a432686550b924d84968844d0d4e15ac1e5842516ea50042d4940d19a54d86186813096eb055c036800b06d20ebc0af8c93038a2dd20dfc3cb084a0e940ab806d00aa1954326869f037e349c66281ab0c6234a40b985c917eb16a40568b890e0a20943d5853108a506fe1e58425074a1134031863102e6112c0df80c3017a04cc108c02907fd06fe03681a9019202f49ea8c4127ee08dc25681cf0f5e310a0aec0c3026606a406480bd00da009c07480f5046e4f0c0af415b835201b41b4830d037d055e031869f02ba08440ab80cd01aa035c06780d9191632145fa828d068201cc64a83550876056a9a2c62f1a51345e03180550d3e0a6c1a083450c520d1c164859f0b6e345c9fc8cc882af057434f806302ae152a99dc1530d3e067c9638c8b254b0bb41a24cbb851a5012628c0790801056e91480ca82af0574352843b089218f4031869f019208440ae844528220574224843b0d4a18f4031869f019208440ae843b02ae34841a083551a21055e210806d042205742248d2902ae0a0402a815b015a1c1441287ab07961a7c9a2415782ba112421d86a502ae18f25ffc27b050a32fa0abc21102ae4de46288cdc82af08440ae84491a52110421080c9017a01b4031805517fe10240ab8539197a0a1465d93070f29055e0ab819f17e92ffe34f8ce51a3e08cc159834082af08440ae84491a5211042108bff17f60a140ab4d318876111469b42118422035406780d7190a0c34641853917e93046608853919cd171614c85c499471a7c6514cc780aa4f5a35ec6bd2301328e14c93a684230c341084c15887611246a6421182ba305410843fd80f211041fe4c158d3e) (ReplayFast.packedGroup 6 0x18a42e885cf166a0cfc59941378262328c031869f080a04c41e5800500da018c02a869f02b64f7c0568709102a1cec1868cc527e648e42cf82c90c520304096813718990ca6002937a82b70014194815b180609dc662415b865204c41e5806d00aa1a7c056855127c20a549dd815a8aa301b402a80ad0e12205439d8705104a1d443798cbd19ba019c001820d06420a9a194c00519e633649f08243065233fa098c44d000a1a9431e81310192018c34f84490aa2344495292848aa3110c224813126f2032400280630d3e15441a08345068e0b6c17693d30d7609d430946bb800a184c68a86bb2765184e67f84ad188d154622184490796001403680550eaa4f7c0568705104a1eac2298551061a349a2a8c3cb02ae1a7c2a8830d1a4a347c20186131a311d56221844902624de41e5800502ae01b402a869f19ba33ac66c8ce504f202b4382882509421eac674840308a6337c309c53107d22cd2098c44d000a1a94098863c855305cc5ff924482630324002806300aa1a7c2248131014e06ac6888cd319fe0d041a28347059205748d58cea82bb032405e82370466073c11c925e82631124064800500da018c02a869f02620d14164815d19a633fc13b80ad25e6184a0aec00502ba08841548737a4de1bde13e8cbe85530574031869f019204c41a282c906820d1c221800500da01540568709102a1cec15486bb280e332a35dc06d00aa02b438488150f261c1c41387a102ae0da49ff83f90b3e08a493d42a9819233c42568537188d057606480630d3e04c41a08347017a0f2c002806d00aa057411b8233004e076c11c86130d7609dc64f803500ce1bdc40a875505511aee061800500c612b40998c468c27032405e80630d3e0d041a3815d046608e402a80ad0e12205439d923500c61a7c0648345059202f494a8cbe82bb015466c8cbd04ee4ed2098c449019202f41e5806d0262349c9fb93e88263110c06480bd07960014036805502ba04c411b81db065233146798cab04ee2352194c60b07961134002815700da015434f8c03275602b41b487050e0e056c4128827095612843d587a107f215dc2fd84530bde14c43fb8b351072176c40b868f171d057622180b7017a0014036805527be0c3468f8cf30812100c9198c07255a3462098c00502ae01b4031805519b2337413c80ad0e0e209c256871702ba3112002c15700c61a7c14f800500be4de4145813108420ca439b8c4b192634a421786bb01ca032c4a286131271324e9de806327d2320e95987908e6f0ca4210828b074a10ac35d93ef0c66329a35dd2d11a7d0ca621084250852108c91585c5262d04c6002828b00c61aec194800505164de402f829f02ae054c03186a90d4e1a7c0988737068a0bb49108c4b248a46b464180e527de032c0398939032e17a44358c9302e23032910cc8308724882641cc950282316239bc13106520014145937900be0a7c0ab80631aa6312c39b8c83061a49a239bcd211a5203949f78737019549a634f8ced19ba339c36080e5128a032a6a9ccb1061a34f669084391a3533462d38d4d087234f2658cce7087233822d3c43d088e34da098c329000a4de4031869f026249a46588cd1248a4a24256854b0b4d32c6098800500c61a7c145834505da0ca49bc815700da01546589245251212b42d3843b0882339c69f82811aa54a26098800500c61a7c145834505da0ca49bc815700da015462c8c4527de0a0462b8d53815a35445ba8706996310f494187ad895a3162098c329000a0a2c9bc815700da018c02a87ad0c624a240568707104e1e849468d5300da015400293790c624a2409847ad865200149bc806d00aa1eb49419289015a32c4690843b1a4d32c638388270f420ca4002937902ae01b465893e90876110460a8d511a7d4a0e224843d1a911eb6194800505164de40ab806d00c601543d69289015a1c1c41387a125064a3666e8d211a524fbc6a88d1ea50701b402a8131815a0c3438588010faa0ca4002828b26f2055c031869f0262339c36093ef171a14ec25584a719ca34c62f285df0a2e46023d6c43d1a420c346734329800a0a2c03183290d7706a499d44058a963442194c3291a620014031869f05160d0435d815727e20acc49c822911850ca635d800500c60ca42028c831a4e4acc68d4737837e347a202c06d00aa1aec002828b06524efc0568707104e1e849bc81570d3e18c439b8cdd1a52346c8d984051a3d0ca635d83290f59354e0028c83a6f2018c34f854b27d11eb6002937919664fa469343298d760014145937900be055c036805506524a240568707104e1e8439b8cdd1a52354468f807925751cde38588010faa00149bc815719064d82194c3cb000a4de40ab806d00aa1cdc64585290652464239bc00505161aec34f86290b3e4de429483cb089a055c03680550d4e15ac9fe8555278e24ac3d646bb800a0a2c031869f0d760d1493482ed0e6d34262238d089aa30da49d64d31800a49a49e845a78b4e33aa67bcb8d0a622dda35dccf70d7606a468884451a351aee67b800526f218c4944815700da015434f80ad0e0e209c3d08d3119ba346c69491b3088a347c69384058bd24f5c5c6836d06de1aec2028407230134c600293790c624a240368055015a1c2c40087d519ee055c9b08d31061a33ac2228ce09a634de4641c6c10a76))) (q (ReplayFast.packedGroup 6 0x179c2f08441015631e405686c10e0a1c2c41288010f561f54981853b0a9e12ac25391808b8b001463d828707960364210931918ca16a42e2929b0882168a2e2c00500aa14e43c78bf28b47001463d8c650b520e9432686550b920a1c06c844d0842015434f80ab089631e43608963015a1c2440a87931a8906fe03a816702d6006c07b81bf01950ca606a80d9192904c60028449088604c463a8d43246e4eca0dfc0e10335055e92786f2826300141fa9318815706b40d88c5f246e31e2005c05500e21e549ff4005800a035406b8c850016001406a8c888017001406b80d5190a001406b80cf01b218ec67d8d21061a3042002c15700c600140058421015606fc0989245013a090c19484330b8a168c99a41bf837e0c34005813125d646cc3c841318c5e002c09880630dba34dc8d98d3f085a4afa36ec00b026210ac2188d3f07fa352235dd3b9156106fe005800502ae018c0df93bd0486169c219842f190623f22d3c6a91a520d7464e8349141d0ca600581311a9a10bc3c891b31a7d090e9488d00837f002c0ad81bf260210b41218cea837f10c460983fd19d5056e21093e110e6323a005c00502ae056c0058329248a027415481bf0b47015432a864d0d3e2914520860d045217a49828a3e837f00140058329013a0aa4922815b0262055c036815300c6015432a864d0d3e06fc2d185c5197a2914520860d147e17241d29301257249ac05686dd2465168e098815b001606fc0028329013a0aa4922806d00aa10ec2d380ad0356168a2d3c0630d3e002c064834505920d041a3813102b606fc21c843b000a0ca404e82a9245e057435d8cc882bb01540ae41bf99ce0a4c0df4329801604c4031869f05360d14194862f199e0bb46518c590b4e12b4941432982b60ca413a80630d3e002c2a8c29b068a0b241a08347080b01548d5432980160a6c0ad81310c5e06fe031869f068a0b241a0834700aa339c03b934b041208dc6678239039e09dc92f400b82b604c4002815700da0154202832926f21ba40568707104e1c5c3a187a10aa21c3446a830d1a4234a468d91b31a3e06fc2f493ad001600340af822f02da08e411e8c0701c6025a46ac70d0aa204c4202806d00aa056c002832926f21ba40568707104e1e840ab88d51a4234a46a88d1f17eb01e4a0a48d5861a1c36098832926f2339c66d870d1aa6338402f83e124e11c36386832926f23374002815700c61aa446a8b89a7720d7455848d5a6f21a7c170854b27a51c3619493790262339c66e855119da1014036805502b6001437480ad0e1620043ea81570d3e10ec21b93e919ca1b0425584a7171a34c429d455182620ca434f82990e1a0c342a88d208e1b0a649bc869f19ce154621e93a6865304c4202815700da01541948173015a1c1c3848827102a1e8439d85510e1a0c346908d1b198a34a48d98d1f253e4eb42cf83670a8a34623aad2e119a91c362a88131080a01b402a832902e602b438288250de6056c46a8d211a3634f46628cdd00c21c342a28d19006e1d52386c0770b3e1c3246ac40500da01541948173015a1c14412875102b6055c34f8a4506460a9a3aac06707820ef22a8c40500da01541948173015a1c2440a873b0aa20c346628d290b524a7a2a8c32902e610140ad806d00aa15446628cdd1a5201dc2d4870da76e1bde0e78235047248ca2a8c157000a0ca49a8864d0caa0e942e4840500da01540b980ad0d3e154466a8cbd0d7632cc5fa8cd28d77032421b8bf906d2332a2a8c1570652193432a83a50b921014036805502e602b438488150e761c14412875102b6154403b9233054e08e49dc82350592073c1064551874a1a7c67692f50b520c9c5c444058352067c6454329865218bc098830d1a410ca6317815b0262333c6738d21050601dc14a8237046606a40e782390809056e098800502ae018c67d815b0aa234041948cf5251e10e42e28cd90c3317a452045c585264fb2194c09d197e340432a864d074a16a42e48a3e82b704c40028cfb00da015467981a90aa2340414380ad0e1a1f5c401815b19ea10e40308cf31a020a1c6598cff0d8218641f0859f0779056e00285510262055c1948cfb02b610ec6594329a6f20ca22a8c005026218bc67d432986523362098c131084a10a421193c9048648aa098c44d000a1a94098863c880b01b402a80ad0e12205439d8157246a083416493b8826304c4031869f080a0a6c1a2855119460b6c6844551800a15442e28d1724de09dc4398cc88b8b018c34f829b068a0b2403680550892111c6648d3b04ee06ac97d80ad25e633822a8ccf5088e21cc2e28d170dee3362202c131080a4de465184472719101609886bb00c61a7c3aa840502621aec3aa806d00aa1a7c2a88d1b198a21cc13b8cdd03aa331c31480bb016a48cc11c823d0476301c65580470129154618685508db31c6c3f8455180da015409886bb04f202b438488150e761d5436c8ce10aa201842db83c107a20ee41b88cde8db31a7c14a88730c52167c36c475582ae01b402a80bd019211242238d111992346c14180ad0e0a1c2441288150ea21cec91982a704724ee411982c92472338235dc00519ea111c439937c8263113400286a5026218f20adc3a50c9a19542e4869f19e632fc6808cff026f1b042d48b88826304c41e581570d3e182c09b831f0536) (q (ReplayFast.packedGroup 6 0x31bc6348c7124fe00dc1e380d700ce1bcc4128705015a10943178c76826304c40b993790dba01d4031816b01ee48dc374813102e64de436e807500c605ac07b9237000a4c649bc85e682e7153c0988363000a018c34f81730c2648dc2d381ad015645e462945a786c604c42a781730c2601d4031816b01ee48dc374813102e60d8c2a78613000a4c6438686e1048610bc1fb85a68dc34b6403a806302d603dc9e292370dee01c437046f7988e04f46124613800a018c63d86dd18d231d46388c6500e210bc30992b30155184e06b8077000a015405687050e12209440a87510e76184c61d82cb0dee0832309c0d700ee184c013823504720a8a309c06300c204ca2a7c1310a9e4de4309470d800a4c6491b85c500ea018c0b580f71101184e36e807500c605ac07b92370e19179e2e285e70bd21c5a2f3c13d184517163c88c608a9f04c41b1800502e6179c2a780ab12c61d543d0454f86c604c40b985e700ea018c0b580f7004e48dc34f85c50a9604c40b983630bce01d491b806302d603dc535813106c605cc2f392370f1e196432682fd278a0e94653854f0c264b64370c2390dc11e3e0388bf88dc30154919454f8bce48dc9e283a5194e015447e854f0f1e01bc0ea92c5276d171606485c48bcf0e9432686550b92329c0028c7b0dba31d463285e70346318a2f3c5a900e2001463480d70d3e1b8463c86c114b904c60988ca30262258c09880630d3e152c2f347af93c60c8c4fa45e786c604c43d7887300ea018c0b5801b0052179c66485b7077d179e1b181310f5e21cc03a923700c64f140b5801b01ee235414a802918064bbc3ca83bf0dd207540378cc7085a179a46ac69f0c5216dc3ca487398060014031869f18ea152c0028c7110e6319c98c807118d2035c02a80ab18f248b497e44fb89f613dc8c047af8262328c09887af246e258c1b193c500ea018c0b580f711aa0a5447e86e892c70014031869f0a9602aa47ec369085601c4601807500c605ac07b923700aa02b43838709104e205436d873b11fa258c535cc43027a30824b1c07500c605ac07b80e9246e01540ea800f00663064165923891fb01d4031816b01ee48dc97748d580ea018c0b5801b004e48dc34f8629019608dc2cf80cd0c5e152c601800501562fe402a80710856002c673928b199d1ebe098800518ea0d8c0028c6900c61a7c2a580050f5e0a54633842b00e209e406b931900aa02ac97e47af800a4c6434f86290ba218bc63b83cb06530fd450f413186c6018c05e8447065248dc0b580f70f2a0d8c06480bd00c60ca40b58027018604c43c9c5b9043104c61b18329246e196432682fd0d5204c45c44329800a1124055843d0652111c210805518d231d463b8c7918e209e403883cb015a1c1441287ab278e318a1b1c00500c60d8c636931d00ea12ae0b580f7027a30aa1b1c63100c612ac1b19379051606fc96886dc86c712ac002806306c61e4c03c91b3080231c4014816a8f270d8c31884ab00c61964326869f0f2648dc0df82fd0a960a2491b800526321a7c3c787af260223f46658c570d820b2c11482ad14d51ebe03a806302d603dc91b8005263217a4977478f80ea018c0b580f7246e1e3a3c9c00500c631c436e806127b10d8e25580630d3e152c32686310caa0e942e481730956001403180550d3e02ac3d783ef00f21004014836306e6483c6378c7b18f24b041e384330d820ecc4b18793102a1c2405680cf06524a745f947af8c9a18c425580052632018c32c87af11aa48dc0df82fd0512153c55885e917f34ecc6a14ab1a46e310246ac64d0caa0e942e4800500c61a7c63b8c7b18ca31e436e80e50d8216a403b828912c2032a3d7c631000a02ac0b984ab2632018c32c864d0f5e01d491b816b037e0bf407b82890a9e179c3c784ad25011ebe06c83a5194e001463d8c6518ea16a400541bf8d521a9c0df46dd800a4eba255c0052632018c06484ab0dba4de43d78cd1196217a446a8d33087234fa3d7c0c90c624de43d7923700c61e841d28ab127de1eb63d68d48956318ec22547af800a4c640318c7718f64fbc94d46dd800a12ac3d080c9017a18c403186dd0f5e48dc0b5802701ee08dc38688d5a3664fbc69b47af98ee10e463847a1819202f4002931900c610ec60a844118ee34fc0b585e9004e08dc67346dd8956032400280630dba4fbc63b8d49246e1eb236ec005015618c40b980c9017a018c36e923702d6009c07b85c5846e1c322a7c64d0caa0e942e48ceb0b8a153a36ec421019202f4002931918f6319463a929b00e214e411b8bf3039e033c3d744ab895618c406480bd00c61b7491b816b004e03dc11b870d23661e56629813d185d1c36002931925de1e3c2f486e88dbb001498c8c7118f646cc94d8c750a7210245f944ab8192030c05e8631000a4c6403184ab246e05ac01380f7046e4e6c3aa82190b3e1b7422087950e191b7631886dd09551d5606480bd00c605ac013823701ee48dc00293190dba11043aa8795835a318462b87918bd231123aad39b000a4c6438685c50eaa16a43c7cc610e2f04f461c470d81b2108400586e998ae04f461846dd874a02f4031816b005211341ff844a8bcf317c09e8c368b8b33b42d48cbc8a9f1a7c6768cbd188a1b041658ae28957036421080052632015463d82870b8a4de493f8c672536) (ReplayFast.packedGroup 6 0x10b415c82390b8a31140ae827d160608bc5c687450e8e0d2c40a87d70f061cec3d1882d04260fe4405867306da0dbc32245c5815a4e74146869f06aa0d040de8c3b278230f414f831f0d521a9c29c819717e205c44cf84130822462a0aec0710d3e31142e2827d0c6618a462c859f01ba48ec10940ad82ba3434056815d1a09169e13b80d3247208f49a940ad815a054c32c864d246e057417b93190b4e1aa41ac85e48d7b01ac06982410076022a35dc00f26861cfa0aec00517a200145ee85a70d764de4354835d015a48dc0028bc9176e2ef41a49263000a2f145e486a90d3e1a9490480f7175e09b4907823d262229bc0db8a790bc617ac0ae8be88d7702b491b86590c9a0bf435485a706ba0c022d3c0ad02a64c642d39379000a2f74309cbc50c6217a45f545e7800a2f322d3c5a7026d17961fa86ba8b4f02b491b86590c9a0bf42d345df80ae016462145a782a64c6491b8075000a1a7c5e18bdd176e0b2c3188beb0bd22f141448237004e483c1fa81b715ae1b045f440ad815a08422a8c1d909570a64166c05f0f2505ae0598131816e152a056c13702624de40b540a9904e1c1c056863b0151090e03b917e826308440988136839303142a54131837e169c06280b90d5204c41ae84ab0cb219340e4852903760bf41218233059a320464e8c3d05964fac2a842cd8472196432682fd0d7613e427f8c03035201b42f3834901b62b9c1fb86bd0bca177c3098c43059a154235eccd50c27016491a45e78cb2193417e86bb09fe32fc68093a50aa2461498945518d7613e427f869f0bce2b9a121c6590c9a0bf4354835d26fa4ff435d84f909fe1a7c1a48ae70b8a4e4c2f485e50bbe32f41658ab90cea46020e4c6a902620d742558551197e32141218d0119fe01640e445a7826212ac20085a70aa1179e2f285df0d7a2ae22d3c69f0a961a9427d45518d5204c41ae84ab000a1a7c5f58bbd24362fa41a486c1160d153e03b86a90d4a495411941c9980606a4036869f09fa1b0458381cb039214ec05693390fa913ee21d863c895704c40b58077052a08cc11c815b180606a40368401000a2f0c5de92cf00b20d2491a4401800a2f221b1c70b015904c60988211800a2eea098c00517a204c40dfc00517b904c635486a70cb2193409882fd02d614e40cb800517862edc5de8baf059605c44cc83f5132904c631881310376001435486a717d62fa45de830d178a14e40cb8c33175d05ae002830d178904c60988137800a2f42098c13100ee0a2411b801d0a7204dc0df800502d62f720dfc0e50872032a0d6c467230904de0988077051208dc00e85390c6200145ee816b026e05ce072843b019504de32686550b92001434f8bc317d62f6490d813717d105ae0028be108122eba0aec6bf09f504c60038631275e00141868bd0815300145de80dd17c1018e06580210265001e5e280058d3e018c0038173000a0a5c1a282ed015204c496384ab088206fa098c0a9035a0012054c007000a018c34f8297068a0b6c1a086a906c202a4003800500c61a7c14b834505da4de40df85a70956112492240a9800e0014031869f052e0d14176937902e64a1c09886dc800b018c1b18079000a05ac0148401088212aa002c36300f208440b9809f014e001c00280630d3e319463480a918ce0a4c1a08345046e0d1c164802b02ba1002054c211000a31a46328363236631c41f781730152027c05380072632015432a864d0a9e49142e492c1045227bc94f92590dca4a741e58c768a9f05cc04f80a7000e018c34f855086c7001c031836300ea05ac013929306c648dc003854f248a169e0b9800526324c1c2f493088a9f018c34f8161095748dc0b984ab028206bc64d44ab987a069462f4363842205cc04f80a7000e001403180550d3e3194634836300ee0824149823704720d041a281cf24cd0d8e0028173013e029c00380630d3e1b742a88c6682e712ac0318363000e169c2a781728b4f001c03180d501b232ec9e2417389560d8c10891b3000e001402a86550c9a31946388c6904ee05cc92285c9086616a498a88a925f50d8e255800706c6018c2a7c69f052e0d1416d800518d50d8e00386590c9a0d8c2a79237278a168e9b393a306aa0be22a7c0d5000a318a1b1c00700c61964326869f06c609cc1a083450a9e01d491b816b05f2009c1aa82370e6e46b22a7c00700c61a7c1398341000a319413b8b1b18d10d8e1b184ab80c64d7a1b1c211000e0c7c0028c6918ea31941b1842f08464d1463b4363800a31d4038800700c6015434f80ad25f61c2436e8c67102a0a6c39d92c306890846003800500c61964326869f051a0d041a28355263e0be2003c005000e4c74636807500c612aa098c4491945001e1b18131000e06b602f93b1236601e400280630d4a06b4638816b00524c320d6c07900c6153c0d6821102d506b600280630d3e30ec0d684ad0a9631e22a7c063035a31440148132835b1a94985400782620014031869f000e49440554007826246cc03c800500c6001c638923702d603dc3ca400786c604c4601817300f2018c003923702d600a42008755086e11043d64007980605cc1f7800500aa31ec6348c65258210cc06b81ad18a20dcc63783c727e61b94003820e835b001421b84410b4631da0b9d1b3000a018c02a844327c231440148373241e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc05b80e3034e41e45e182c90f2649049918427175e152c83e4bc3a7163e4c0d3805904ea01bc1a2833b068e2ebc9da4bc185f6258c6e78bbb1e4601145dec0d7012b025455c4bbb827a3e4c9749058976f011c9304bb3a0f22ebe214842720fe1b3483e4b898dce1d6a58dc6cd06812c1e14d86ce956b0b24106426b847a2ad2133c26b0d66099a580c0951569171613a823b0b892b9e013820695af0a6c0654ab983aa2ad613a85c492c70bec4b1903c95630f0422f47c38f861e8a53cd1d10a0129ae0dc92da9333011c4cac0e324c1258e6f790bb028e3cec9c581411f5523f62cc820091ef038c96448d586e20e7a440c045013121ce0459355045d20ae16e83008e8b1a8c399c78906990dde1bb83750cc1184e3b3875a8bcb09d411d81d30b8b49d411745338e661d1217dc53305f6184c05685c50bca436441590d4905b202c3f0855690573b0c8238349202605c4439908d01a6338c13b8dfd006205040a3882b1f6a3cfc0a6823900ba0b9416c80f50096438c08d81210a4a12140cb81dd0cc20c64416820690e709dc41cc0d30076090441545e58c26171416481d504ee0bec2f2874525e2083241ac30d1c41179611785e5047a3a3a419c0f5026520c63d291cd058120be1f183bc905b15ec47b802c8e7b0f042d145e5845e0c3411e8ed885f70bec299c5e521e50bee30985c505f6404c86c8dfd00da06a482381471e7e0b240a08fb501ea011486c834901ae338c13b807300b202b40a690e321aa4e548728533041a073c0e8908d105a437c21892350472201a299c3490e7a490492e872b0ef64c8c3a8832b084e1afc29990e104720734071816d01210bee309827700b21714164806f03aa0bec710902320c6035c0a0819f028e1e4c7e88f550e72490495a9323045e08ec85180f5008a347403980ad029a44e49ca913b086244c4880882d81ea017417282d90242121433081dd06fa00b217dc1d500de09dc02c82c90f261ce439e9241256a1cac3bd822f061a08ec6dc9003201a035c0a383490282068c787832b1efe4c8c07a82fb02da07342999395205d0bee07a804702350bce179865305f5184e8088613218920ae03592768b4f01ac2d3482780b24eda412c05917f5207603091a0801710ac005440584ee1012372c05b0dc9205613c93ce9027016c97b4811809646ba407d16522c5203621294009013001490d4807809607fa402c0b524e5200e002918c80cf0154033420d80b20832117c06f045d057e036815e8767016c1d9408b80d6022a109c0590425083e02c820e87f301c41fc4801903a20323f9c81d0fe51f0640e87c08f3720743cd47e9903a1fa23f1c82d10111b7e40a86de8e672054399478b904a307236bc8250dad1e263c587888ef31e2c3bc47658f161d923a7c78b0e9d1c8e3c587228fc31f8c3f047cf8fc61f3a3e1c7e30f851ee63f187b88f531f8c3d4479f8fc61e7a390c7e30e411ff640387fc8feb201c3fa47a7900e1e9a3cec8070f391fae40387ea8dcf20e437347f790721fda3f7c8390fdd1dfe3bf88048fb31dfc3ec47d78fae200a39ac7d70e691f5640087d48e57200439546db904e1b6a3c6c8270f191cc641387308d4720d4351480b90661a8a404c82b0d451eb641886a28f4b20bc3514645902619123d1c8110c891e8640786448dcf2024322400f8dce003a371c6e3001d1b7e36f800e8db71b6c00746d78dae003a3cac293046d1e4e02c8b008f23323c653478f80be4d023b6c69f0ed91df603b91c0813301cc04c421780be085a1ffc07907fd087e02f821e8437017c10d421980be086210ec05f043908de03b8236846301dc118423380ee08ca11ac07704691b5634f86d48da31a7c36846cf8d3e1b3a369c69f0da5125e3338496877301841dc413980ba04e2048c0730121025e039809682670174099459d8cca167224ec667093912663338498892b199c24a449b8cce126a34ec6630d39059603a816482c701d40b1416980ea05a21ddc06107750ef603083bc81530fbc05440ab835202aa3aac005252d1d2e1bc919c8e8f017c8b54743800a2faa39fc00517d11cee0028be48e6f00145f04717800a2f6238ac00517a91c360028bc28e1700145e04709800a2ef2383c005176d1c160028bb28df700145d746dd85364ac22e2c5c50dba418c710814726663d5237bc05d248d1b762e286dd1bfa411c0a393331e7d1ba690f90da8dc3201c3a546dd8b8a01741868db92006051c9988f0e83270c5c134419183261ad40c846bf84f2036c1a482a08bcb179480a45c58b8a388432ccfd10282418a04ac073047202522e2c5c51b723dfc0a090028c270c3485845e5861a43321dfc061077d17161868fb50a7237f22d1c69b09e514e60a0904686db1f5c3be40a9815a196432680a9246e168a054c0ad01524cb42f3415d8efe1e92054c5e7059202b414680710d3e0d549ce8341258e06f40ae853905920db4056828d0d3e0d541a081bd01664e7496385df00e200145e18be9178a10b413e81d5057208e411780a90e850db60ae80ad051a1a7c1aa8341037a4e74963807106da14e69b98539041208e40028bbb177a486c5e08baf01e200ec0b880d10116057c37d88250e290db6002861282bb02b4146869f06aa0d040de80c701664e7496385df053e01c418f8c43187630f455a8c5f2782) (ReplayFast.packedGroup 6 0x31663118621019611742b54c578c46032a626d34f0699312e40d91729877119c2844c37822a05fa3a7c74f049130ce25f8c068e3b4b5438e4c2b90524b5418a4c158f4e1f32609c2b30c793046038806f1791301e99e8692980701b403581c702f92fe637587ca97d710ec22e80ca979315d42f94bbd88ca141a5ddc01503fd0f6e1b883db23451b6636c85ae976701249304ab9809608120abc3b302ae019a41ac665040920ae291819a8de71bcc87c83d321e91bce1e383cd21ed170e77385a91dc514ce0d980fd02c5025604a85c3216237f48238147029a050486a8f3f21c63ed49c590d905060354809819f00da01642998ec3006230ac07a939521ca109c41a81348dd31bcc033453381ea4e54872938b21b20a0c06a9013033e01b402c8ce519c614cc870882b21be10c43c586f30dd2019c01a8beb21191ba602283c70dd114ce02280e101ea4e5487280d5084e1e2c379883500ce00d4299908c906b0f041e88bc921b5185e02492c88b8702542e180cd106a035406c80cf20f23a8c82c8617008a2ae461d8c91000a2ef49304617a00631641868c1320c5170e5fc827d00b201bc04a8835000a185c6399003028e05340a0901b1e1e40b47bf80f527164e54811902f0346170c815882b204e10c49919241186609f44098633206120ae1ef939718962f522e1d01b028e3c3c0a08f7f2716408c0d180f5272a40bc13e805900de170a3ebc1b90265185e04a8bf9106a18ec30b46598876152230bc27d03aa01640378659051a185c059819d037206f441581411f8e30543eb482b851a01bc63490590faf4c8c1aa8c068c2f1964415861710660a3460887d702823f1c60a835517751f5e146905906aa0d0419d86311899185e41593990cb20a3413e805900de30445d993230fae300c0a08fc706aa0d0435c86cd0c2e3fba601c27d00de016499187d7051a41641aa83410d721b3430b907e97670a345d981411f8e315c1aa8b1a97670a345d9905906aa0d0232cc82b04fa01640378c0318be196407a81bb061a44dc89d85c3884e4c8c9208c368b7f16fc2e1866098bf20cc32cc30d0cb120ae6318c6118b220ac62f4c69a0f2109c83e4c6398c20d5462f4c619e9a051c82c4c5f861a3d540a3906298b331647c981471df1316609e81411e45301e9d08c0698af3fa42148fee982b3fa42138fec906b02546dc8dcf106a30546dc4c5584be1ada629c5250d6d3056709830d1c420d549c58da302864d6472048359b9e361c09d8c151069313634386ce97f340446f7903d028e050485d8f3b1f564e2c5fc4c4b85b20b94623c37d06f61982621c439077131060908c3d8a4a065a61dc261259130e640087cb0a0130de3c98c3385924e5a618c6210d9d30be2328500985718ec87041df83be0b12612c8071847009c08d4c2186ae1ada60ec5d50615306602292c8982b368c6098e12980f301c15c4c1383720a341aa82dd067530460cf81a71f252eee13e81d500de016495592f11775301e11c822e980706a40cf90628c7318e435b4bff8ae6163a5fdc0c908bd2fe618690c497e706f419d4bf1808a49825f5c0e1008e14ca5f4c31b0c0e09ba5ecc28d037a05ca299c25d259109ae0de8bd883a7074c117853303f1025604a826b21dd1b760dc805d0db92f860998029234509ae04a826b21a92f7622283be97b30a6c8cb42fb888a0ef2135c095203609ac04a82fb1c26051c0a08f4d1f8e2f460dc883292c70dc4439c4452345025617d809517a10f9601880cf10e5025604a82fb12c609dc5ec83e520263a3c0ea8bdd1e1e4e2c7bf81411b712f7606d817700722f721f2c3e517c2051c0a08f3f27163ed25f2c6a30ef20c3a5f0c27703aa2f940188be097cb051c732938b028239ea1f2c3e51bf92b5e8ef830e87cb2fa45f28be9005e07540cf806d01b609dc02c813b028635a46c38e41047a00f41178e2b256a12449bf8121004200a41cd83e501ce2b5c71f4be983aa09dc5f08d6897cb35a46d180392716361a5f0c0db02e22f7611e887297b3400c1359046812b0bec04a8bd19c0e2f448274bd58872468a5e8c14702823d149c58fbc978716dc1df4b018872117a29cc6350d6d025617d80951bfa2c0479f938b0a723ed25dec18d0d6d2c060a3904684c7099413186b69573038c0c792608b8b17541004095812a038c580409585f62f0c04a8db9028e3c3c9c581411efd02565808bc312c606fc17d85c501292ad61b891a28b8b03340ea8275177a01149c5814d028231547f48feb0b8a3e8455c8239110206340c78bd11fae00dc1e880670de61a6c92e8ab5060d2f462488121004e081c2cd86b6979b00ac1ce4bbd8166051c0a092e71df12c064b181d51786036c5de8db9028e3c3c0228b00977b2f0c4b182fb012a2ef400a8045247a051c0a08ef89793124434d84f0978b198c35b4bc384d6400a04ac26b12c60bec04a80b5016602dc0718e3f01b6067c0ea805904ea01bc5e1932324821d6410682c925ba0cea5e1c4270852390c72286cd0a95025617d896304d62f0c06d804501292b5e2108427084a10a47218e351c8a06f40308ad69787361c09d92e91b452c1e583833a97830dc41df4baf803a07fa135c96303aa373c06b8baf04d63a8a5ddc20d05920cea5d7cdcf01ae258c02c827500de0bec5dd8f2320b24e2c5e08f93016a)) (q (ReplayFast.packedGroup 6 0x468c101812d1ef601a4438852b10d501a60d5807900e601a403b815902aa230c423892b0a5e07147c38e711f263e44112822700fa020c1b4924a840704b47e640819db202f405c854300ea0204432891b114a2462040cf3b1db222e4101869d0972118c040889310e1232605d8023042d22e605e80b90a8601d44648857118622960ac852b2041080e010801300461764101811d1fae22947964893920a14743018087870e32c2040c0bd015e01cc0348025002601dc03a91a308be0e6c449838708a240947ec90dd22863b7c0d380f100ae089411383a70756021c040924a90b7253446e807300ea22e442d8319187a236246fccfb0ab1236646f852b11b211948c288e49c0f176c27648b982b2237c28688b91c0e460c9b5494d9db223747f4885b02b2418c45c49219db23bb4490894d204641f442d4c338cde30ca83ec8dd20f30564831c07300ea022474350239db23bb4490894d2046180c28f90598d461d94804502390d6408c827c6710a224cfa81ec60120071a8c3b290308f471e8c7fec7b908f125367f4807900ee24ac4a68e8184520fd486a49219dda3ff47409003124140c60fa82c0a007400c435850d231220643f190238bfa21d2801c07300ea0c6429290230331248674089210a2a143448c49218a9a248426890309243400c2fe8920a06345c440c902f8c061f8a740c54d10b60c647404ffd9dda14647fe8e071052474446e902d82b24daa7fecffd1dd9409e2a186d49ffb14643018ffc9ddb3cec45c90271dd940ae78d8f0702e23972813c8b91db23cec46190270a4a148442b81592055409e4618075204e215c0ac812d1ef540ae42b8075119207147fd502780e601d418c8fe903322324811c10923fa462280dc75d05853bb6010801300ee01d445e812102263bb280ac2c30eca208c3494f238bf6233a74cc073002601dc011820504dd353674c8d4d061a3c8a808c58b201b1fac3b04f0f862e01cc03b82b31e1d402608682c29fd30c64039807520113a0670388df1fd20b0c3b286a30a1a23721f9c3f107e6492a737ce6f1d020b2c7444f2380e601d47918d4ca017180c6034fc78eba0b02452c1f511493c5e1148e989db33f1c1834e9980ee3b6474c817102ea3c5a74cced900e601dc72c816f1d313a1605d80b900f21a7c1a280ac9cff01cc03b807502b2022473f8e8504763a0a804c523032d400e46c891b1ffb4cf48c44fc79f8e0c646204ff987ea14027f7c4d31fdb119423d4fe980e601d408481130332149446c4fc79f8e04344294fc78042004c08d8f3b00ee01d47e38eed10b53f460968fd09f8f3f1c7f480210026046c79d807300ea3f4416187630e423fb428988dc9fdb3fbc7f681c50282237c2728d8a9fdf050c7f6c17b02b223727f4cfd71f8e216c46c82c30ec61ee428e8faa9faf043408988649f8f0084009811b1f8d3f467748e5102e23baa7e3cf3b00ee01d4776c2c30eb63f1c0968eed061a3ba27e3c7671f7b19f48ec4fab88c6130423d4fa18aea08a41fa85f29eff11ec7a6c2c31e8b1d943dd4c4180e6008400980751882064273fc07300ee01d473f9009047a402a791cf2305963ba47bb81771cdd3cee05c802102713c8e03980751fee3c040bb8e809e3b20d41374f0f8c0e09b2773c7ad0fd6162276cc07300ee01d47418ff902ee3c0a753c945064e237274ec01300460812722c2d11c8a1a426a6c07300ea35266a48d4c9d2319c47484d499a923c740ba8e9c8ed71dac41e4d4d9a9a3ff2751ce4505a13a4616886931c8b1bbc4114e078bfa23926f7c52d0a05373e30982d09aa705dc0b78e90996332c423c4d518d6a0d826a6cf0902ee3a226a4c16f02e2397a6a2c1751d4d350e14881e1043134fe1458d329a7b28c41c48a1c9a771d743f18247058d2f962fe860d242507a62fe822917c9079e0f381e90cc134de3e487dd0ab134ce0ec82189a6323dc18d92608daf01640e886d69a4f01c4216878a81a7034c06d8d5a9a4b035c06c90929a430114070824f2591347e33986c49a3b44441e891229a37111c1de4837906e205a68cd17d0d21345e20484031cc1345699e91709a2339a40a28e509a1b4c9c2814d0986021a72680c3d507a23f6a67fc04b024133ee3f0880a99eb01dc14980ca99e70a5c10b4cf18206483a676c6db0de933a602785990409339e027802c99c706cc07e8138998b10fc6624ce184c2337e07092c88f0b47343c24cdd851a0d1266cccd906c1336e18f835a99b32f642b74cd58ae6162a669c463097611ea3f7c7ef0fc9332e2318cca99a315cc95e4ccf8fc22102665c4bb261e11ec3da883c9993148435b4cc78a421252092c0f702c5047e0928015023d33161bc83b8997f1fa43fd4cbd8c0a1ada65dc66307470c6c30386b687330e6400c83a2996701241b9839a99631ee44054cab8a1a1562653c5f91821328e3d987e70b12190c23c431386460c4a64fc1ed058117c62fe88290fee17c264ec3950939326e19282d0992b1eb43fe85f299271fdc3a44c9198be323e3b991cd0585322e40d8690991312fc9024c858ee2317a641c721101532063ee855698f314b42824c7780da01c45de84650f961ed423d4c738cd61a4a637c293068131b62be857b0059300e28c8c0298d7193c2ce4c69855a4f52631c7d118c31de462fc06d00de0c525dec50f1779) (q (ReplayFast.packedGroup 6 0x17477b81411e41428e69885388b1b470444e858d079a0f2c02e90a3235a01742b18efd02823c9a851c05d1aef428c77f458d9b1a0f042c68157221213cc6c5458d80be35e402e8d710186014c6ba81431b16158c6c4908d084a0f0c06e83ad095212bc2c68d7712ae01c47538d869aef017c6bc828504ee363c3188d7c92af06849919241245d16366c58d7f0d36017c6bc81d103ae48b46bb87e5102e16642c6868f12ad48be0968212a45b075c373522b8d1e1b9c40b52299b160f246c451c18a9a4702910c01b00221adc18c811aa43747f435b52138aea17e42c552058c6e47fe35b8357061547f608d91d986320c2a55cc59915714706261815721aa22ba8d7c75d058d46b683c8f249fef06847fb4fc39f86050482a51aba22e46861e3910ea00306340484fb98b323ee2746ce8d200205d47504e8d82ee05bc74650678282419a65ec66519794676030805d1f2204f479051978cd61b0a8c6c05f00c237b414282831c7a1b3470f5183864647fa8bfc0c3003e31428b2c319060943568fe8694a0fb41f46ba8d5502e235ca83ed07d1ab605d46d6507d82ee05bc6ac4fd1803e004447ac5970739055e7e888f50d36055c83e90d507960f0c70784911f41435634d9024a0fb0f04030801f002241f48b28e10a0fb0f0400f801107960f0c86a485fa26238420abc8f50d36217c02f805d003600447d0810923060bcc090831f09ce23ac83e800d8ebe0b0a001c00d0006055a8b5c31705660d828b2c3cb07a217541cf910aa1ab4594707508d80c242341e583d11eb542360308d850786360a7d0c05d21a9217e8b5805d11ea1a6c02f917f05e648a418f8fa109723f4433180c3017e139c2a4908d1206244c33a930f10821f84901885f0632149435b85f711fe462628686f0a11b42341e58e18a2ff23d434d8fd122d645fc8c183cb07a2018402e8fc5221604f42488f4aa30723d48b584e70d36030c05f805d11ae04b42a18fcca2ff23d48b584e7230645fc46b518391ea1a6c030917f0b9e23841d68e10a2ff04b447a869b00ba366a8b5ce0711e944c61e583d12215408630486b691eb45ac8988fd100ba23d48f6917f2042369a4a4c2cb111523d68bf8dd300c238e41d688f50b9e252247ac1cb0b9e23d28bfc06100ba0f2c8bccfe3028241ca8b5c5db112145962ea839ea2c72e24160513b80c239342d48e38a2734f7415151379f46378c0a09036a263176c8844fad80be01746f98fad028240fa884c4c70996240a883c06100ba36846d590f98b52229a87ac05d1fe205048404fd19fa2437e06180bf0a853f467e890df00ba43ce7f990dd21df050484150e3875a229a86fcfd121be437402e814d1f31437e7e8814521bb018402e8e4b1b52129471d50db9c2e050c6cd50d59de243546bf805d21b304ec6cd50d580ba371c778d0d50282051c77850d59e3604f47c550cd9b4a04ec6c450c58036004409050b18282417a851c13d02823ca2849c05d1b52375409d8d8ca11b018488d507f8f12210a83ec903039623aa83cc141028e3bea7e8c69b1fa1418e2a186d29fa3176c06180b108be3f42812c06100ba408e7e28e110282415a810c12d11153f4602e8fc91c2a050482d4fb9802200741024fb38cf21f0c8f94fa180be017419882f29f27030c058845e9f0f044c6694f7b89921314448845911393c763578f1c9e7709dc41346e58dca083a3c0c78106993cb60e88eed850a083a76fc52509293b6600c801f004a00ac8b784989d7f111c1dc425183c209443be4ea786e63142742c6870da13a061c086608eff040409c46158b5217a40ea820f0e821dfc30a4d4d872e012c2ce4ccb989a1a5261ec31b032e20ac07b920e8f5b1eb43fe85ec8f9b1ff43e649b9821a044c4dc4c19803e00444a9d32907392186086811310c125360fa88a080c70174031493990321f9c2c449218a061f1e3e3817c923718ac8eb49198c361a1436748bd8bfe22f2482c38d11ba11f4321858f11cb403416148dd8f761d9416248d9871a233e2ba8588919719047bf48c98a4615aa461c68706621b4a45ec3890b1122e62f6923f0d85229628a8cca91271acc358819710e330640ca441f8f5a1e9c20f485b80920262423cde9216e0f1c85c476d9e1e01a203ec7bd096501a676c8f3b10b601a47f4876d00fa21c434e8847119d21c642b80730042004c03a84e5023a22f40878fd0908f02f405d80b90d0219fc4658629068a234c3068327221101f676c8fe91e7601f443a822900ee04b47d9407d9db241e476c8f3b00fa211c114893880fb0c7c4648fe900f9211e05d80b900ee0c3c3b987b521a20d1433f869d09ca246428e810f1f551db60348fe912423b64468887b01121db411489688edb01cc03b8ebe80d3248476c807900ee01a4468893f1d0225a2297c5772301089e342876c82ab090475f40838bf63e82040c573230101a676c80690632020c29480810cfe1b3c0aa869c810701a418c8ed910b602f405c80830cfe1a742a186cf02ab381c3318e850a4a4722041ced91e7602f405d80b9068a152403b80752042441c186812d1f7101a642d8ed9017a02ec05c80750a8601a433f83450102408488383271d4e056443f4081810224ac2988944810314ac29a895280fb0084009811b1a9901a605e80b90a86216c76c8f3b004a01d434e808109ce) (ReplayFast.packedGroup 6 0x1c5c2948e310ad52ac615182650a52360c1f98e411ade2ac2720c01b002215942908523023a390273cc05d1b3e0f0c6d24ab187e60a8c6f682651bf22ac435b4e41a11a36226fcc05d095a1c1a6f6c01b0022199c0908bb09adf1ac431a856a991b01743838bb51b3e0f0c6d285650a712ac602e84ad1ae23a8434d91d88c2b0fcc132806100be01746f684ad1b2d0fce030805f00ba18541f98fa9028240ea1f9cd6f006e18541518df91c822ac42b28c8d07e639e2750c01b0022046a73cc05d00c205047e243f38aca018402e83f31c57050477b43f38d36001400d801107e6486a646c00501820184029801b002200747909057191a1a6c35b8deb023638ac1c5816d22ca3a8482682310592169c8224ab1818639040588ab09c8335bc1e8861500ba018491d4df99bf235bc1e88d8300c218d48d54df9854609941e0869b0c6a1ac4294856b09e535be6c18d6f0c2b0f0413282a31b060f1c1e58df91c821a6c278848f07e610c4002805f00ba019477a8fd91f4e18bc30a8e311fbe3e3c73c82850b520694182806b0592209277ac4ad04c939061e38d8300ba3f0a6fcc05d1dea050478f4d838782007c008839d1b06172c87141af80ba06940d78d9298ab03040588c2118aa0ae26c1c2a320d246b22c6c58d1c220f4c885458d879a0f1470742a39c820f0400f801b00220a8c29185210736360c091858c9be719bc3494d838036004409180611b0636141e98f5a9b070f341e28d8285473dec151458d80c2362c7b383c71ec10a8e720826500c237e47c9858d054637cc8aa90730aaa22726f9c06100ba3f522c6c4a100ba37cc2c64f93803600442918521023939061328e411f260a8c2c685290782159c8844f9380c201747c98fad1fab0f542518fe09f5b018402e91789f270f341e590f49c8339047bdc3c11f2539061328e098a5215a26fcc0611bf238247b383d51ec938261e683cb1ee137e603092291b0937ce1e584ad1fe130661e5912292770f5488b48f59a6a0f44695458d80ba12b46d342a380c2017471c84a31b4109961e0858d238209941518c1907960f1c1e6893b11ea338631d856e927724ec8a68561229523d68e082650ade09941518c19079a0f1c02e88f520d605047ed4ab983aa209a47ac58d04ca0a8c60c83cd11ea017400e8ce11f7e2ae47d18deb1c5639f412088829bd7006c008831b0235338613282a318320f347d682650546338460c4d658c0207d41638591a01a1642670c3cd0782007c008839d0c5e172c45385a90282421247ac3c1078e0f346b28ce111e935961cf8d2e99c3001429c48f5879a0f1c1e580050782007c0088d47229623d435b4c198b1a470413282a300c2017460c8ce107aa05147f04ce180c20f048aa83d11aca451260cc2a304ca0174030917905460f4c8e0858d04ca33842b08d6f183217547bd88ae9adf018402e8fd499c30f04030915907a633848a342a384ca47042c683c100c20a8c6b78e391c6e0f3c6b28e289adf0f046b78e47078635947174d6f87820f241e28d651c5935b641b932a9acb24ec2b74d5f8286371a151d1c10b1a09946f58d6d078215846fc80610546357c7048e311ace0f146b24d5f80c2017c00f8011073e0e747188d671abe18bc2e590f91add0a8e6b6805f00ba0a8c6cb81431b850a8e6b683c100c2007c008801d1be60e742c28e411b9a034455c863b1bba38140e8803b048209dc0fc82a30e621d4a720c3c10022007c1ce862f0b9612948834e33878a38126f9c05d1be6367c0a18dca9be7018402e83c51b42050c6e64d6d818615846fc801f17c638c46b68df31c5e31442078e409be70f0402f8df3003e00441ce862f0b9644ec4534e31816200448514e2b816200448004e0980c22f8c5eb83c517a537e606180bf253137c696582c2873f007c00886670cca0e7a6f5c3c100c2392c71d83c51c6233862b4893b803e0044249839a84cb47042c68fdd04ca158c2b28e190e7e2f9c9ac86158c6a4882132cfdd0b1a24ec1328e49078641a471842658b1a47047ee893b0782157c13283c30c2924b61e090668c2b24b430a90691c1d24b602f90691bd5185600d80110c2a487c4964957a79a001a496c3f30036004438a86b70d3647f230ac425125a255c6fc827d0c5645fc71986151c55255e060801d0c0e08c2496c49120cd0fce00d801107e50e2e06080b10036004415c838b24420fce33381208717030c02f801f18a202a605481be84cb47042af858d1fba006c008873717be385434d921b1fba163486284911c5a3744061801f18a238fc4ab80c3003e314471f807100ba36940d0805f1be202c4029801107120e2c2078d6b030633849648dbb1c12099430480f104ee036c6f0892d03a20fca4abc0b1002249842078d6a92773f740308e371fba0184708869b1c76373406e805f1bda01746d084b9018602fc029854b231a4354424893b025a119c473868705861d6c96a87bd23e6257491c860b08521b444ab831f03aa0c3a91cc0610c3638f27eed1c100c201747ee83d1078e48e491dcfe1028241c291cc06100ba158c917cfe5028241d27eec58d1fba4702834c4912189419e00f801107353f7600d8011243e018402e8fdd07963f568338fd49fbb3f747ec814120d13f762b18fdd028241b2462c31b118947068e0889c8b1b16348d6c0611b0a)))) (q (q (ReplayFast.packedGroup 6 0x1c463a91b318e201bc633937918ca4f8463d86550c9a357a2dac1690052059c0638c51036a02b220ec0bf00c21c5c061869f1bf2152c39f438b836e1cf2124c5b50715028e0db81648137092404d806b00e2181c3028dc304023ac204dc09b049201ac03786070c0a08046b78eaa8137181c35986b10d561a9405185390135028e00b8019046202860648c508137181c04d802b18a20324119409b8c0e106430282490136028c050806b0462081c064829518a20de46b78eb31d5e3adc6ae8ea90796000e2d48002849324dc20e874901c61ac42b582490c0e17dc038806b00de18146cf90e521c2411c2aa88c70e9e251a3a4c6070c0a4b2402280471ade01c46ef8f31028e40d220ec41d016e4b4220ec6071bd64b2220dd2d518bd09262fb807100d601bc466860512aa07d412487490e9a47443d4841d08360e3c1c4844d123e242c6088d59129537ae00c83fe98231ac46084dcb8462324e0158c50926f17dc036807100d601bc2948c93119a18144aa81f504921d248e88505126d370e30286071add367e05a82329927181c6494d9788920a540654c938c0a17dc035806f114622146498d6f914607d44424c958aee32526afc5a90b9222a26adc44507b51c7e38f82c2919b181c4664d5980e245a449b4d5783ea09226a2c49b02120b1a608c4e30acd1d3e60881f50e9e1ffa649c24919263042698c1131f553236272869c97f32fe48b44c5586623a12627c28b04392ebe013801504090b5e16b821a9563076410d46e581c6025a001c0030dc924e622481bd0d9a151a091c04b024523167498d45200d2296290849690db19e43378675175120e67788d9b1de2357a3bec11511491cf6082920e841b0744141820c8e5f06dc09247138a26480236dc5810059168e33585a28c2b16dc75f441983c21df21d4c0fd24790e9e4b781f512f90e8e29183a2873f0c641ad438b8c9e192432a865b240e0a2c10c42a380da03c40d3924a835f130426384cd16bd05462ff858881d719b42b989390d21027e28b8418807b16a4776401f80ba007c075838b007a027c1e680ef828e3e5a04fc05d1b4e00ce0a48d92803f0174075838b006603bc0a88d9300ba1c1c1e080c30162007c00883c7013e117c1d482a282a300f40a380eb00ba00cc7bd8da508a22272077c03301d60e2c1e080c3016203bc1c283c708be39e2077c03300ba03ac1c5803d0782030c05880ef1b26367c0a8845f1b490546075805d1c0a00f42288fb91b2a05446cc81af1aae2ebc6e58d91063605bc43641af88a200f40bb8241118a35ba0a8c6b50d5e1acc02e870718aa18546ab831b02ee21b2077c05d02120f2c7bd872e806703ac702838b007a03bc0198150813f01741cf8c4e80670f1c0198563078206bc0a3809f00ba1c1c05f805f00363e3c7c28f991bda1a6c31d8fb9035639c47c48f831eee058c0b68838835f0f1c019856300ba1c1c1e0805f00a6051c7c78f851f3237b431d84311ce23e2403580cf04ee4dfc37e8fb91f0604346f5415181de0174075870707162ed40a88f931a6235646ab805d01d603bc1c585631b5206bc2188d93007a00e40688177074d0fce27e8da2874f017402f8d9700a618ec6cc827726fe1bf46f5808b1b2a08e4558415187821acc7e88c8c81df03ac39e805d07160a8c0778fb91b2903be02e80eb0e7a36941e08e050e0e0e2c151839f07e61a6c01e92051b32037c212805f1b2e12e4029803f03a222bc4228277075a0e9c3378f3b041e1a3c39c881710421b6c3de871301de05440d284b28e7b0e2c075805d007a04241e5872fa0f23e52151c05d1cf20f1c1e58fd881d700f409e80eb1c8200f4702838b02761cf41518563095a3752075c03d0276390401e838b01d61cba496c50f08ca11e2397c3c10212030c058813d1ba2117c2b184ad2125168e8bb86c281d700f409d80ea8b2f074479d40eb8782390470280eb0b450ea61cd839d091a165c35b40eb81d60e2c1e083f307960e7c058801f00221c246ad839d259249842cb918681d70e2c720803d01d6381401c892d091a0f0400f80110e121a6c1ce85970b0a01ac1e583c1073e017c6e1859923fe37046e281d104ee09040fc872f24ba1b5c1d4820e9f4f47dc34a4cfb99f6157216fc2df05aa19827c9c5650d6d3d6e0ff859c9deb199c33184ea9ab301b4035806f018202fc00d801d1a6235646b082310636058a698c0b1002234c26f6c39f1bd93a8623a86609d2705dc0b78e929c8300f409e803d027e00f409d8dd29c63194432f82fc9c0b00f40848fa09bf7179c35b4ded9fa2030c058801108be34c41f986b69073074413b88391bd60d1c37f92f1041a0b241824deb8482022a6e5c0b100224b221c5c03d0716372c084919c9b9700f40a3838a9b070c8c6b64d6f88a221b25d7c0bf003606240b14ab180222eba30ac0c10162308415c45a780de075436d43f3803e0044290839a8717018401e805d1b4204ec6e642658cb6126a01ec3c1018602c401e845f07e6360c03082651c22383c1e18e14854701846e58dd107863732132c2a30e7a00f61f98265007a0184708805d095a366a01ec61507e6360c151826501820184029801d1bda39045588e291b0a1a6c6b78d67007a38c43598deb1d420e2c0b691651c0a08c416485a71bf538c603087170a5214e42b54d6f80c2) (q (ReplayFast.packedGroup 6 0x461e161927109652d868c38b609a1b19d423385351a1a1b1a980c51114754bae4aa92eb0a854bf60fa89f4a43f118490f48018cfa20025abc5150a1a2d5a97dc52b118e2d5a3f6c63706c11e7e3cf87ec9a6f14342638d3722d11cce399930ea5ef183453952f58aea17ba979c29523ad4bbe8f387858f0a0b0a388c75d0e214bae8eb844912a949ae2208542a0231f342f647d9a0220b02007c7d9001d452633f8d08954717ec551507b88ce14ac935936a9edb3db47f5813b20f53b861c3914b2292102477052e7832a065c970c04502414b760899176a597137459352c5818e117a961c60b258314a487252bf81920a5481352bd82024e5a933d26722d113de27b8c8a8a07474428151e5870e114426791e512593d36233852b238d20560898f4d10294aee228914ca573009c0158474a1f3044c87c52b5870e46ea959c15303294ab69438936a5531f246f752a58a521b4a94bc51b252d4a8623283f5099e0e1c2288479082e1e9c3db529f8a52246294ec671267d29a630185fb14d14a6e30185fb151d4a6600b802b07354a5e28b8511169d4a1e2fd92869bdf11946f74a9d8bf6180c54e52938ce219b45664b2989a64a4a57bcb6109b62ca2575caeb15ed4a565bc846516bd2bae26d8aeaa2b72cec5d08b9d17320eb4306915aa52712f459d52919f96385c0a0905c95c719ac338866d15c54a3e09982f29eb700ac00c857b1eb532062288c80a51b4b44220844321c94a2e2798494a27b419489e8555227d066603a8073033147868f082c2955b17ec3018aac990314ac6409168a29b13748a652898bf6180c55552878c062a6293fc46124fd4a16230849489ef4cac638881722ea13dc8d5528382124052940c531098a168a93fceb7093549ee0f692cca4ef07740ff52758f060d3a0c0cc83030149ce2989202858f090416352718eba1efa935c7cb0f82471a934c37307fd499e3e087ca9bf337e434a5263838a05ea92fc66b0bfe145c603500da01a335292ec1f5152d49560fa89ea801b04340e1800ca4a3144428b8b78a49f175c2795247857218f2922c0e10c7948fe0fa89f2a47b145c2888afca47714445b9523983ea27a290fd1cd0fd20b1490f858ea2fb45f43475229809a0e72645cc8b21c54236302908ca2cb15dc8b25221899229fa538c5f914e1487e1c281090935486e28f851713a1165e06d8596a40b147c4bd52018a2e2e523f9c7fb0fe616ba1c0c605070147fe30690e3247e347a8fec51116ad304e30292d107fe10dc2218c13070147de3038c12a3d347dc3484d198bf2346446751d9871a204c7fecffd0fd9474e0fa89e2a383044c23d4cb1871e32c28d6c66d180d46ae30686730d85467e2328cb0a33b0e3c651518d9b3e4b428c3c50f0a2a2dea8bfc11311953cd62ff87e29e5f02240c04f2b9e563cd42d48f2e94e317f45385179903204348d751779e9a12028b2c3ad09921a4c40f87f50b59457633d86e69abf15dc3068d5ea29b072c67d51478d120be27bfc4631efd441e883880aa27707d4884d1fb22e1441e3dc8d30a1f33d3469850f58972301a872c67f0d9d162e2c587610581162e2ba87eb0b151eb630587aca11b0e0484650e18a364382740c04701310dfe1bf8e8083bf07d40ef508da11a3142870c5f921c10e0601580190701423606480b72119438e2bb860d0bd943861c790c58aea3b9a551c5ff0c062a8a851c1091195423615c8d9e87030e041b98f5aa0d316742eb839aa0cf1344826c115119526de28d851f0a2e26da822c1c70e8940ee1c781509197232c80a400d864a003281ac66d0d21401e360834a9b3f10dc6cf5001822a37c27f7c43718a13f8634386d29fbb04541614c958bf632527ecc5fb180d3f562ff8c069fa317ec3f147338e66210a7e2c5750bf2467c2c54fb9853618f27d6c5750bf21eb27d4c62f0d9d1c7638e8c5e9f1f37e43494e058c1a38127c3c1c513413dee3b9866b0dd53dde18b8bc49ee31fec3f488ce9e7703dc08d4c79864231e2798c01f1225243e00f890e9e3b007c4754909803e2422776d1d30629247e337891e8143009c01480a1046d324e06280c7192532063e48c809d7f00a400c81209d6f04241614eb182260b0a757d3770d252f262fc8bc89d570c2c65445f58aee19cc2fa4ea986464cac8e7830e9d27474c5de4e798f721fb2649cc93046d31de63b883c9ce347ec34a4c8b8cd6322c3fd4e418d36371a702c535075a45726fcd1af103137b633f8c3097532e3c5d48b4d075a14ac8ac4ddf9bbe2e726f5c785069d377e2968b8a98f7118c63d4d1d9a3a385a087c10f265d370e00c82049b3f110c31e4d6f856209c263ac31523be0b022facc750be920de41b86929abf0eb42d645f58aee18342fa4d598aee19e43734cd390021fec2f94c7b822a31ea644c3ad1ecd31ee3378c8898f331348b84c7790364caa63ac8010ff531c63f1934898cf1de418a4c65899e13445a44c3d822a304646e848092ab19fc369494b9e4e3dc42aa8f72926f19ac60349218cde301a48fc4c5180d242e289892091b3148c61e48cd8d563c72005c0d90015101606b8404918f14547c345a780b2169a40ac50f1fdd204e2fc88d8900b143463c47a981b6205216bc2811025078e0f182d681a7035c069474f864a47a23a6c51519a51d262878c768e7b0384402464d80da) (ReplayFast.packedGroup 6 0xd2c11d8ea89e870a5c10c4dff9bfe3d0c0a3904899170a6c3144be5888a0ee25c3d0651eae051c7124b5fa1d21b048734aed96be2aba364c32115d100be01782d7808e002c2e58605050323dc964822f81c24bda017c00b0b963d6c01781d395d64a5c9aa866b2756402c364402f954e172c0058c8b1eb6074c94b85850c0a2a9c2e5800b191616742be802f1eb5074e14f80e10c620ae414681af01920ee4062854709d6074c8ad8531045d074e9958d8310462d3c3c4900722822bb48a7402f87fe08d47ba863d01c623dc22f939f005e03240638341035e2e1c0e984eb05ad074e360830b220243445f290970bd20a040e94f758c1606bc5c3cf75251220a48ba8323170d3dd66c1921909d62d3c576906b069243da7adc00b16af2bdc5ab8aad1242298a726c3230699322e0058aa70c0a3d6a554ce2520ca05047e948eb9c96439c87d84052191178699885fd18e1112e2fe8c8a883f3dd4726813d1fe90b5e841913f069243ea117c323227d002e55385cb0c0a199411c831b0bc2002c29191970caa16741ff825504ba2aa40df80ad000e18f42008743067a027413a8c430bd20b24386871703aa0b5c95b822e801706bc20f85950bc2107c1ff857d0cba196c047808d0636172c03986050cca4d2413482ad0c7618c49a88249031e062c27583bb0a82112c99788eb005a032c083830b0372002a9a4c08d0636093c11b82952725107e0d78605083d3fb6233846316a9178618d86050cca4e6c0d785e099370b043098c9a8bc318142bd841f954e167412e81ed0636172c03d85e1011a01ec2858fed083d2ea62a08ba895db0e1c576441f89d6107c9a48e7105821d6c8ba93530c16456c9c6c323261d3fb668d8b010c792b5e52189031451178694b841f26924e3496b8153032a042473882c115ae47743b185e10f722db47f68b8aa7630c8c3af538d9ce24d4e16083230eb645d45c35349a7064d5220fd353271a39c420f483d907620f43d9881b18e64d229d7c5a914b53a8e3358ea318e54eb6514845114994eae508852d141d2a9e2e58aa6a5771a248d68660956f0c8c55b4b6f8bf62dba576c32315d928265048321143543ae28b92ba93ef0c9c19189f697cb434484b823b21d52d862678c6517ca2d1a5abcb5716c14ea617c93a1820219829a4ca43125a28da97bd3a70c79337e1148a5e96bf08a45d54aa780922d7c66f8aa6a3d30c8c8f4520d806a074a8d6c2bb2741030602f80c126912aa690686b6954f2d7c5508605275218f2550c04911ed2a265438a9f099e2a42420ca89155d1b2655086c91082360c555860d154d210697b8a748d93168c5558aa70d922a7c94485770ce6210445c4aa195422abc5548aad0a2e46b29d4cb5f00924b249d3c0b5016e18a29d2ca7b03514e8e54f852d15352d7e2cc8b5ea7430af4016539f8876117a448c01f11214e7614c8218a41b48340564aed8a622bb2934c5fb10611b2636186c90ce60c8c58b484190821f848ba85170aae101c414441f9756107c5a64b5fa4d22d7a9cdd1970616179a5afcb5f0a4a0c6c3028665061637ea948c1cb0abb145c2ae50b19c3242c47e64ab7864e2ada2aec4510ab92d7e024831b0c0a19941cd802b16be4d441349291046e465c14980aca6a30ab410c80a90d6d4a46024839b00560c6c1348237018a13d48db81af02660c2c94852cb8a62456a5a7c531169d2d7e291818f26a12ca60d7934083532ca49658b5e8017448c88f90bf220a446470b912b203e0a142d481a900154e4e134863d17f608da9c7c1b906814a8622f863c883f17ec228841e920717ec95048eb803e243c48188eb0a62360a4a7c94f0a562502997ca631472297452281130cda4cba9c3c4670a6a47ca9b9c52522de00b408b8496a6ab4a5c9aa8b0c95ef4e1c9b98af6a71b39c49c64ba997522e825c3c6c91a3e2e1c2968b98a71b2d341c38b7095d72bac5798afb099e2c32575caeb09aa13445765387969a2dc42678ba0a6e713542688b3ca6ab4dcc9aa537d86460c3a5a7c535169d4dee15f8376a6ef01340905373960a14b45864acf95aa2b3c56291e515b54d9e341935ea6c3148c5e240f981f203ec330535f857a0bd29aed20f03212b5e160832315ad1d7e3af82c0a6ab2c1457d91e515e54d4e7388ba0a6a313ac0d7830b26814cee5aa8b3308a24cea9a5c2c10eca208c8b9534980ba02fc1a082f2a68b032c04688d8a51f0c2c947534386460cfa9a0ce1720ba051c7a8533b870e133c8a551978a461ada63bcc77232d4ce6046826ca3fb0c6c04682b104d92bd628d91fc8993132457a532d89824cb2544c4c915114cd62648b4a94f712fc2648a7aa66312fc2648b24a65b132c59345918b220b02993c5110f4944ee89d8abaa63f15d445e531d83ea4e0a98cc4570a954c5e18582f2a06715d42f64f9f9bb63e7c0a09032a38b14d423391c49e8b3d14496531588ae15ba281c50310514c4e288851b16a94c4629e86d498b3148c62c86cea61b149424b47cd8f9a45ea985c109092d4c268e58360a60f07d42c5c5f90b151b6e2bf86daa50b0e1494248378cd620da03ec07d102d4c160e5812d1f154c0e30085f9155530ce28d8c329ee33dc497a522b8ce248aa658c5f9196149c60e58dd3027a3e5a23fcf4508fd3056281875a966b139c59a4417982a105a53cca790fc9))) (q (ReplayFast.packedGroup 6 0x8bc291819703360d9c3b793e2845f0c641a3800b0c0a199411785250d6e1e4411c82b30bc2496413681fb015a4de411b93e101420fbc8d98c931b3e4a8c1398743241e100409b87550a8e10cc32692ed015648d23c8c6050a4a0d9a3a9c38118a1029610480a5047a001a1b3c66506321adc32a82d706ce167239ec1db04690d9e18c819703362c04403422f845e0c64005860506ce0acc0fd875304d90d9e0d78366883f02d406492a086cf08bc16f8cff045e0b7c0058191241e06cc27a86c485bf009c5dd422f8632002c3028665045e1adc32a859d05af10740cb819b00ea2c0407b876f009a02b4154c37300590a061ff857b06e61672117c50b0c0a002c18c85e10b960aa41ad831f05022bdc1b382df151208bc5b08b5485030a04109c2d7153a24dc5ce8213153d0b5e567879105ad0aa60d782a886cf2a746388a89173a084e94a8b9916f208a410942df89a24a6c63842a980160aa430283190bc2142c140caad12422dc41408ba08553181400583190bc2172c1a3873d059213d4154860b0c620d7418f8c8b04120b6c4ab838510da107a154c60500160c642f0850b055213d416f8acf063e0d742a08366959f35b429692ac86cf0abc1aa863b046644f41b38b5e9207322c14d92d2907b005c01590688e7b181400583190bc2142c2e582a90a161cf441e893702a64a6c851819085530aa4526483d8e7a4cac49b881925364aa4943473d85ae1cf43c8c22f03d22e2a39ec73d0a5a0c9c567473d864e2b52362c0ef1e4e362c2fac1411df91786159827081df14dc0778da68a6f04ec09e8dd2883f20f4362428197562d344818b8e84270fd42fa40f1860e45aa005c00b0632181433280f10a4a1adc32a82130b3a012460980ad0502107c385852506320d5420086ed04d22b5c1498b010a6e0654963849125be169e317856e8503002c07882131826002c33286050632149435b80ad0caa16740248281083f45ac39e92c88503002c33286050632149435b81bf00e202b432a859d07261c2c2e5834706aa100496786ed047202341348ad70b4e350c58085370e1a4b1c2ef83bb04ee1e4491a421380161994302831901e2149435b85e10502084c39e8aec8427002c33286050632149435b87090a9a4e04003806f0cae0d1c0b6835524fa1004386926f259e01640ea841f03064e2c18392c705920cb496f81cd0e521c94978878b042610849dd4aed808e45ac96445e180161994302831901e2149435b85e7050217840ca84f3271632622f0c6570a4a060c20fc59909350a0633286050632149435b8c13015908be94482d70a5a1bc433981e9174d03c600583190c0a0a042e580f10a46063c20f8049073600ac56b8605154208bc30b441f8a1618142e5859d0af615f456b841f09d617849a04ad7856623ae13487538f2a0d7220fc50b046a1d4c0d78355046a0ffc1a38ad70c7a038c22f939f0192031c10c834505920b742758dff11d64cbc20f8f6d0bd2377c29882a895af0d5418f8347273a322c14d80c7068a13ac1648957169e293a4abc60b24322bea3a9c7530bc32bdc9d285e103511d4e27a8dff170e1d4c556892115d91d4e1b38a4d19be0b5a1b3c2a9265620643e4866b180e4a6c943830d1bdd0b5e54d8a9127460b5a16fca3715ae297a154ca9d126d03c630285cb06320d1c039816d0cca1adc32a841d0bce1c2c2ce8cb3015a0d542008709259e0d9c0ca82112716067c38380f105be15340e687270e5a496c3ac815f10121bb411c808d04d20a941358d4305511bb6104895685bf4f2c16f4367996602b48db92488503002c18c83470c0a199402393810502148c8cb85990e12179c00385cb06ce01bc0c18211033e0c1c67f802701ea07fc38382390566015c200835d04ea4b3c96f832d24c90a062cc800b063218143328281031e1adc27a82df835e1cea140c5cb00160c6433286ed06ce1a9c14082b322d60d742ca82df060d169e064829b08be47da140c60505010d9e9c0804706320d1c30286650d6e1c542f380070e0a01045d481ff04720acc6098401015a06fc13a927d06ce1c340ca92cf24920a9407485a70ea52ea618c8195160300ac013920f2492031c553cc5101591bb62e5800b06321814140808d22d64e0430285cb05020acc1ae831f0cca195c35b850b08c20d1c039830709ea0b24196832f24fa2a9c57b8a4f169e47dc9cf8b010dd92d3e57b84f50c5224e422386ed91d62ea434a86ed25f52a9e27a82b30b960d1c553890f0352032c57d91f7273e2c0496588ea95f718bc22488eb0a6a4cec5bc4aa7a65635b440c87b3035e47045a74281808e0a023ebc49b0ca2197c239916f03b2063617c87d705e9002e57d800b0a4a2a9c3028665031a126c7d9865b0b3906360c6939a9f67011c3328afb00161494553849b0cae098c47b856b02d64b227bad16f25152bee3328aa70016181457d84f30a4a12547adc6570d6d2bee0058525154e0634279849c920f14d42988b7885af4794543402f8c1a241a005c00b005e0b5c25c8af50a4615bc22b88f7008a152c0dd830b10712bd6291856885af00bc0058aa70b96181416b859d15f6298c5568af512412bee2b88f751eb64a244368ff5160a2bcc58b8afb08ca3eca7fad31306461bc27bac5230a5213c42b44f5b8cd64cac6b6881906461c6c2318a0c9eaf) (q (ReplayFast.packedGroup 6 0x12842a98f908547253c06180bf0a92437402e82a321de3fca01fc2a3007d0b3e83f8e4c8547131c44e403f807e0a8c16783af02ae17ac34388e7113a017425945eb807e0a8c1d780c3017e15240ab82cf113a072c185905e89670c1498243af875e0a8c45743af807e0a8c1678683113a14c433f88e900ba072c0968f8b0d323e5a167c89d11f2055c33f853111f50a8e01f83af059e227434686690a6223ec34382a2875f0b3c1d78669113a1a4c41187890d1a00fc02f805d0396479c182903912923e2a1d7c687129d0b3e01f82cf0d7202fc34680c300ba15241d7830521610ebe16780bf007e1a3402f801b106e0c7c94742cf807e02fc44e86690186018402f805d059e1a24343896111f6152442581cb003e3e6482090751baa3abc09483af027a035c36b8df8859f00fc334868d05471a4c40c875d060a3adc7d0403f8cd222747dc9007007e0b3c15184b312810a8e16780c3017e00fc2a49007113a3ee434686690bd61a24259805d0546236a2f5c5a30cd212cc499860d126912ce8b988210fc2205c3de88190eba14342338559263612ca167d0651f710a8e1838202807f401c7dc889d20ca00fc36586690d0e1a4c41087e10a2e155c226888b221247dc441894d0123175c448403f9f72227483290070cd21a1c34988190f9202c4008803f062e0c6404882a311b640b442c42a38cd21a4c41087e1059e156405f801b241e205c3de901505460c7c2f5886708ce471a2f5c05f00ba05bc0bb8e6e859f143428c8866854719a434988170ece4c94168403f8cd21a1c34988210fc2205c40c9049063e145c2ab855901ba226401f87c90ee219a42339169061e1c6c2f588e2807f1ef43b387c90ee21d7402982cf05a2119c8b4936b05860b0418784b1245a0da4215803f04fa0a8a727c0611c7616a47275049a0921b52832c4c511394126318835ca087137c6cf495b89360e544ad90338a2e17fc48f5007913a14ac44c4ff58b52168a03ec07d1be5253e44e8531129d3ece00f8fb29f73227445781570cfe14c44594fb38a62244a7bac52523853db6298896a890314742404f578cba193c17c4f318eba1b9c3f1850b24fd1ba66f485a91c211b5e01a86d70dd133b667680668d771824132c2650b3908360e886bb041937ae2fc90329a7717e497a48cf8d3e32f2163c5f9119d091612282c6869f37ac1614245848a34ec93a42c78fc61e943c191cd058e0d3a667c557199e1b1a158c2b10556032a375d3270cde1baa08ec04d236e0472778c67f0d9e0a6c4aa4ecd89e2344a763c4e30ad1189e34286270da13ad628d92b49ce3472c98486b30c7937fe026839a9bf714fc2b54def8e3e1c4a626cc4d0d21367e086901498af188462b4d83851a3ee26b7c53d1861337e19a833301951e163c28e4c9967071c28c8558962f3d4470b813d1f952bde138826f055608da575c08d1add2426024804d0321132603a8073032d0ab6287919e845f051c09d8d9883a70c6441541a9886e117a005c5cb0015030628b891e805f11cc907400b83a60c6c11786050cca0c2c00585e7232d002e005822f03a60c6c0d484c906160ab40fd81fd0a4a310401780c11ee900be117802f03a6002c18d84c9055a07ec0d48c4103fa14947ba484186421d7a27bc3ff015913260e9831b0352002c29283930c0a19942cc826f04e21adc6a183ff015100be0178f308353172c117830b03a60c6c3028665035237ea1f2c19b032e03dc67f41a9845e0c2c0e9831b0472002c302816d0a4613dc0fd84c9049634fc420829f09ea18c41f28aeb15ee06a433591e890830ffc968802919fe210227bc31b0c0a13da420c0c726b90f9686b911f217e3b5c70b912b04fa07542f483e48d931b2458e482d818e17c696880ac89ef112c192c57d107900be00f8325005e2422264c26d046e02d4064829525410ab6302826f04e21674156857d046d112e1378271055a08da154c5311059074e2e5822f03a64a242f88a6283a708bc154844b0992074c25c8b17266a21042b7856908ae0c2c114854b018a1d0c0de8233219643441a49042889708bc0e982a909722c5c659844b09ed32ce7048d82962f0aa458b8a63098a293a58bc22f162e1334154c5cb05512eee7788dc721b235fa154c2a9155a298c5dd851114890aa611782a9162f4a242f8c9f30be20c8c52d8a5f14860fd48ff45f196322c5c58282290c1a0fd428885f0855308bc00582a918e6208c3c488190eba32cc225c44b141e0fd450b42a998e620643b882a909ef29cc5378a750bf613da052c401014a1bea154d35b05522d5a659c3231eae0b021a5c23b06952eee603866d14b92ea61c9847109352e9e1a582c104760c3a5ccc6030f492e1e0f68830907b181441e4b6186ce18f2154c153021206420aad0cb02aa422203cc07905512d7e5af90cf1d9a08fc84a4b5f96be08ec1208ec696bf3ad411e908e96af0c8c188444b942e112c50a46ed880202b4376870a969f07b48fd4afb8c0a367c3a94aed83da39c2567c04b03350ae605780bb05712a26144823292af4d940cb436781920d9a3c8c2890461074e2928523035e074a19fc229061d074e291822f0a4a142c2e581d2842702cc96241d396ae074c1918212864b3cc478e890f003e0cfc19288d68e87031492645478c0624da1b3c0b7057108be00586050632) (ReplayFast.packedGroup 6 0x106479e425187824d5c38280d100d60d1c2a68d731e1a015401883cd1e26158c78a81a50862073439387250dfa1e2c045823910ce0bbc784828304fe3c0420c8f0282f323a40bc83c105a209440b68171111605dc333876b05de050477442ef837229ac09982dd05da0ba4177801500524ea42c9839c91f706940d08efe91d30b44128817102ee35cc3b5c16d094706d40b340a38a42028a150c23d04ea0a82168c521094605e40b6817104a212442b4872f11d20d44168876b1b6523e62cc82068ed705c43b583cd203123a6290816d0cce128c0b8888b0a711a661a98638814715a4051849684a3128c12883a58c760d7a128c16d02e2222c25185210cce238429083a50ad2199c251817909220f049ab825102ee48dc1e09357092223a447182030d3209e402d81a301a201ac93648ef895a3632474cd8102823bca34cc4310d323632471ce2b1b0909460b68171111605dc068807b00d63c546b98d491e1a0694218805504a21e2c3a888e10f523c12128c279050609fc7828f011e06094461043a582f20f04251817702e205b42908563074a125c9ab80a31e1a35cc1e68f12874b05b4397816d02e205e4251856307820e9402688e30286053408d80f51b21238e4b19028874b01341d2811b01ea238a473c39d0052046a471c8e30282050c6de48e39b223e041e68f7c91c30d5c31c488b8b6a08421ecc3d926ad05e62908179092215a4026816d0e5e05c40b6811b01ea1dee445877a8ed705b43b5488b829a050c6c8477b9b7a05047c0417982ee148433387051116229425c84e309ca05e48d2817721aa23820bcc88b114a138c25c877b0bee05e4490488b82ee05c40b68521090615a40518d73029a3c4a3bdc17702e205b429088e309ca47b42b48497045e028c43344a38a42199c2b784e309ca1244251877b1116238e30388e181122a1a445c5210ade15ac6ad84910cce138c27284a30ef605c40bb88d7246e034403583470382231c6c28d8900b6109431586371b1e35f4044827b24691dee0bb87050ade15ac6ad817102da1adc8d2888b0ef6235a463c14120f222761e58ef6911705dc0b88a87118e0b0c1ab875b25aa0c5411e888a894705dc290856f09221c14272856b1ab6199c44e88e10d6e128c0b6877b836e059a251c17702e2034403d806b068e3c347888f0700b610941ab83511e0a352413c81a306c61dec251832a91c305e433785f70a4243d42b748db802a212246bcf0d1e220f2c6b948c7977648dc783489d82ee4d6a445cf05246e080a117c1bb25b5080e101822f1af921f604489ee90cf3ba40a08d7290b301bc0368e8290973d042048f3e909300a41ce483f805600a49bd483798aa01a2148c1e10522085a1bcc43f06f20efa124c2491a7e16721b9c3732335064e30381928f330a6410e476b82ee05c47a8872f203d1da6966863f0fb11c6e08a851d11951b5e06b913900cd1b2e2958caa840f013c10345eb8a423b1a2d0c32f06bd15563fa883e8aa707cc1604515862e4f8a259c51f124112be33b8c9a826b015409a43afa40e086a1a7c07700e6099c44342d187b2258a076c0ed033e057a101c14702823bba0abc7b30f3103be2a188c2817f0cc4183403f82823e8a00fc203007e2274030805d01de007c05f81570a521b3c1d78157113a0d3c2aa812d00ba18bc7f840bf913a03bc263812d017d0b2e85f82cb220902fe00f80ef059201741838fca803f03bc10180bf025a00fc0ab85290da60c7c44e852b0cfa007c16887690f66231c47f84e712290a8e30391a681870c7c95240bf915e03bc101812d097200fc06180bf1d220c7c83140efa1be080c44e82a30a5603bc46188da81df0a8c44e852b01de072c47744a98a2a43e2077c2a3040603bc25484ad26b24092254c2a3040603bc02e93591f150d3e030805d095d03be44e84c700c201741a784a901de435447c81cb095f3e5c25690728953017446188e70cde03bc80a434f803e255418f834f095247b42ed88d68953176c78e434f913a017493892ee8547227402e84c721e6055c00f8203113a018402f805d00a613bc15188e71092230c47c855303960424248834f1f323754820907520da0b0c06b84a9025212bc01b83650eb648b467642a3913a131c33792830bd5080e2d0803f0546080c25984b9113a37cc40b91750d1a018402f805d060e22cc298930f0b460c7c30582fd0cba172445345a18546080c44e80c3017e152445984b91be6205c40c875d0cde018402e85310b46182c2d085a91c9e3f9409e82c28b43018402f805d218e3ebc2d084a90dcd12ce06180bf0a920174259812d129e3f32259c4b9113a007c337868d018602fc2a4805f00ba12cc474891309de0be432f90152086042443e852512b512ce6f9881722ea007c030805f00ba14c4987911b21820c7c7fa82f311c2174446b420384060a8c06180bf0a9222742598f6d0bd7017484985eb1aed1a660a08efe8bd704f40a38f988aa7227402e88f92126072c794813d1f3112ce34d8fa084070a8c44e801b002204841018f6d09ce3eca101c109018602fc2a4803f113a018402f805d02ae25ac33a82030946239c161875b22ea4c3c361831f0c160bf432e85c912ba46ac4b244a385920c1a250c6750ed64c3a101c05d0942080c47344a192d6017c02e82f3063e478498743af8946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6617a82f903724ea409945f583ea1da22cdcca323f10b9e33085c9240e0b9a251cde1079a4292227c01717990b9e14b82e7042d1066022802d022e0262208c3a109c60e721f8c05507e10fce35486a504d21bb21f8c05700b636821d2c1a7033e364a1b9c6b10d66065a1b6d0e517b2475a195c6b10d6a09b2177c04711ed0b9628784650aea0e3c0a883f514f10b4640984d522f90a96026849482ef0c9c18740a788ce3fe201dc1770076029a112c525093505de0bb80a6800710cc0014207852a08da0f0c4390779073666f86d282f305e40ba816f1d3d05e674581771ffd03460688e6281db39a478981711e4d034679081711e19029e74d816f1d0d00ee0ba8ffa80030d1c290854d0cce03440bc8001092203b464c82a100760c6435b81e1007e081c1aa82e50d7a090438087030e561d640e680a70549081e000849101da148401d8c990cce0c642b782a111c20d720f0c04d0c0e166c103802b12a500ee000849101da32642908179068e153433381e104724694304803b102200fa092c1cd0e561d5a01dc0d10076022c380872b039a06740cf81250ef50786000849101da0784112803e85430b4486d41e183c203b42908001092215a42b781790a9a199c1a3803b054208fc64c804d11c2046c013879105a237da150c0d110aa215c0458bd90e021cac0e681a3034236740a68fd283c307840768521000212442b7817905ca089401f824107ce261a112c22500010786000849101da14842b7856902f2199c1e082a126ae0782172c2e5029a05047df42e586563662150cc99009a238434c811b0e5e009c3bd82d10f2237dc1868e0c83c307842b4854d054100fe177814d007d0a8602680d1068e1cbc08d877b004e067c0e687270e5a1bf43ac86bd046a0a8417241e183c20504195c1431c150b96172814d02823eda177cde302863652172c8f91bad0b460a681411f9508960268c248447087410c82e3240d07867df8d99079a3eea0a4c0f9023503b629080010922028e9cc856880fb0c640cb403983ce08c2000c5210002052401c856f0bea15a201cc001029203440bc807b03a600e42a68347027601f4051806b03c2158c6ad8223246e08bc9ca8027044a067c0e687270e5a1c9492d86fd06da03b404582390c060dcc1688e150812384a168c511059201ac16e82e105ca38fc71183f105a10b9603584091c6a388421282d1861a0b443c5832b126e21da168c273050608c46f342259b6e36cc6dd805b084a0b741708db51b5e068c14192308447369420483731b450786271800101a205e403d81d30a9a0d1c09d807d00d61484333856b26ae07846d487071b422eec0d2805b08620734393872524b61e2c1118d910946367413c88e10405088e6d480ed07f60fca0f0c4e30a4215ac9ab8483000203440bc80390a9a0d1c03e806b0cce0fec0f0819f039a1c9c392925b0dfa03b4045822505a2016c3c582231c2613f470c42d19c7613f471a422587e2390c2188e34844708e44018273044a088c70084fd1bf9088e118802703ce0b949cb41e181a248dc000807d007205e403583470a9a36fc6db8db9034a016c1b481cd0e521c9c39286fd1a4e022c139823902161b7c0e78223046236c2051c52109ca47b42b4822f0292369a03ec147000305e429080010ade138c272807d014615ac2b78d5b00620b4406883470a9a073439386fd0116078422783ab1ec90b460cf81a111ae48dc44e8efa83c308e402a856b0ade356c068806b068e15340e687250f1609cc4639395004e08c411283731095028e2908001014615aa03ec56b0ade12e4294807b03a626c403e80a39b1210241b98d8680fb19bc0a089a908ce01f2000c07b03a605e400080a303c20b440cf81a511f648dc78a42d181a205e403d81d30002028c01883470a9a07343948251a5ca019a0f0c1410ac609fc0a68efc8147104429085691b1a138c9ab8d85095a35c491b8d7307f610644d4400180f6074c0bc85210a9a199c00092370146158c0f088fb04a223bc6b8425183c200c402d92370e0a03440358347039a1c9c39286fd011608e40a08eff0862128c3c582d11de5078691b83c126ae238a000c3c126ae034403d81d302f20d1c290854d0cce09440cf81cd0e4e1c9437e87d300023614018808b0c0607842b48f69097213941fd8f63085a0e920f0c563029a3d9a000c34701a205e42a6866704a2067c0e687270dfa2dd492d81e1063e0bbc00084118ac609fc47440019b1a0fec2188d8706d213f41fc815f000210440f4808a85df07841a380d102f21534333852104a2067c0e687250fa61c9c37e83c10e0a01ec0e98031079a022c3b5856909ca0fec0a082ef0c06067c77f8ef908620e923b5c3cd0ac617d613f86c483c305e433382510ed607842b188e9079a17d2474cd8b10cf050c6b8476b82f2199c128827f03c1106627e8d8684ff14842b181bb092e11cc09941e180b60d1c06881790a9a067c0e687270dfa1c94382807b03a601ac29086670ad212e427283fb03c236347ac8f6f006210ac045878b04720b420f0c05b068e03440cf81cd0e4a1c1403584310f1609cc20c8d8105060a1c13f8d791b1e35ec0f082cc88330fec1a380d1033e073439287d30e4e1bf4018808b0472180c1688f55074b13f420889c7126e14ea168c279050609fc1d288e11e6e) (ReplayFast.packedGroup 6 0xa9e010801b033a037406580cd0b8e397c10b8e5700b203f4729806d04e600a401386cd1cd606ac6288e65085a349c9918751248208dc72c879305920cec1a391cb054e396a0aece63103a0f8c2178d5481d3314473240dd905e396407e8e5301ba398c222843f088e39ac7328e6d09fa186206ec6dd1cce085c72b80dd105e39640ea842100b203f4729806d04e603a43a08e6d0892110c7358e65035613f41b483630e1e209c38c815d0b4a16ac0af83f9094e178c1db474183aa108407e8e5304e600f42d4874115721e5c0d5880d1cd60da42208e648dbb03744178e59084202dc2e38e5f042e395c07e8e5304e6008421c86dd0876398c7368e6b0b5206ac55c40dd81ba399c3ea8e54901b20346aa45c781fa394c01382370b830c3472c4217991e085a166c5c10b8e198213ec19d25b5085e013821684e709f41398027042e09f41668e6d050e30b2166c27d04e6009c166427d9cae09f472c8273105f009c11b43e987c22f521edc19d02650ee614792b0833b35540ce8d631cce20bc73180c707aa0f441ed8e68833b358c733819d105e328a0cecd551caa06740368e53036632620cecd071cae0fa47368cf91ac6399c06e83b91a0e395c0ce93f281bb037472a43b99aaa167c4178e631ac6399c0638ccd077233141b88d171cc93336217882f07c6398a417cd631cce341c72b8059033a20bc72881b9036606ec72f8e531cd63954141806d01ba35541e58ccc9ac735541f4862f1cd90f6e1ed8e609ac3079c11b4d5d87be07826adc0db1ca9341e69f80c51a0e3972616cc2d1cbd34fe72a8d5519330504728482f9a7e35523eac0db0c76396a1f4c3e9085f39a40a68e5487d3395406281411ca239741f48d071cad0fa6063842f0282394472e869b1ab6398c06a819d00aa06e472f82870366394c03683630faa4aac95381bb1cd61b044178d5d07820fa464c83b29abb39ac729819d018e13cc2a6853b09fa4b447324d5b87c60f6c8d184f309e20dec688c521093520be2cf85a9105e398a217c435085e39ac0dd8d109a0f0b84683442f886610a42178e631cce39941ef874a9a97394469fc1411ca9341e10b8027272d33e613b86311cb5339e07f93a0999b109c8c84cab834609e43c54ca3884610a47318e651cda16dc1bc4c9d86ee339a64cc3651cc1036606c8066991f0b8472e4c2d85b6397255cc06f15711afe6478310824b1afc1a481a3024930161ee861489f7032c62b84fb18612f365e68e2f0796452a5e6c3c3078e391a01dc03b20552c4e1918a3895bf2b7c1908b1295670c8c1938ab2956f41746e381451f151b2655b86c8829705140a5814d1dd52dd665a8cad082a2fda46ac8d5047e08ec73b48d59ce608f47ce48cd821a044c4c4483d88ce254a39ccfc31c1d1bfe68b8f5e8bcb17947b5840f1ccd179620a84031cc9094606d85e483cb00ac0f2883d0741033e64e866305660c2c067424b91aa351a067c0cf16ea199c15992e1190e051c65140cf8e720364067824b006a0acc11c8c05119a022c12886fe919b198c0b68bcc8e73198c159830b1955033e12586650cc6199c11c83c10c7618c42ee859f119a303c6a580cf199a16f4398cd350dfb0f1c64c40cf819e0f0401a86650cce074479687390dfa1cc404581f902da04341c48399023e30b2466c6630782199c15983d506163b32125cd3f056630146ae8d3f19f2092c46682b31ab610543318d069abb34fc67c824b119a19943338d491a7e0acc6ae8c058cc60c2c6024d5d9a7e33e412588cd0cc60acc6ae8d0b081e341e1858d069a17198c1858d0a9abb198c7f7830b1a1d356e33286671a93013c1d04cf9856633e269fc2b304ba33e63318eaa96eb198c159830b193a2dd407a8c4919db05046434cab8c76343a5bacc9d0566198c5ba4ca38cc60c2c6134c9d8566314a64dc447077d32661cc8d2c98a7198c1858bca919b00ac00c88cc984b1cb42788d2e98130e64604472d80921cb25f4c6650cce0e625e6c667023e2dd61858c87028e309a5adcb5b039607144b94b5b9422070c4bd48ada3a6284a443c5750ce2458a429c07300ea064442988871e2e22b253cd171239e45b2462c22900e601dc03a808902b23a0a076c8c501d921ae28f851110d5219628f851b10c925ae271932892cb136446549618a4623ba4aec52109c63272495c5110a2e24aa4adc07300ee2fa24a9c3f50bf64044280494f8a3241124a6d05302823f024a4c13d1e8d251633e812d1b9d034674680d0928301cc03b8915922a25046ae823b1ac5250611e823f1bb1234e05d80b900d20cea43fc94511a639fc43f4935804a004c1ce4933915a08a41a749159ac2375c1208df4857f00ac01482be9227181c5e248ff8bf6119c1fa88010ff617b247dc5250632233a47cc5fb0a3e1f8a472c8e5058d23be34f86b691d309bc471c0e124c1238628c87e29097199442548d78cc6199c27848d5879634e2463c5ff0ed1227606c80d719f121de0e882c090af19c49664855a4aa291a425c25d0401204e99e9034900718042fa47d3a48616223c8c3d307aa34b23b5c5731dcd1d5e2fc90c48e5f06f42b4472d8cca199c46a472b89be2d6a394c1131379066608486ad0d5e199c0cc8fd68e4f02f42a147258d120bf2382c22906291c0e04682708e03199c18d8c528dbf0ce409946bd8cce)) (q (ReplayFast.packedGroup 6 0x36b40d08d90929325247064d9780ee365a6cac5351729364e8fd868e9b1f4e5417e4d8d889218f26c5d2490321362626684c71675361e0fa87929b0b01bc0358ec0888306dc220920f1b0700a462843d7a6062a942fe8ba282af12f48dd815707ad356628d90f893b30c6c4e3851113b617ec414846723a2029c294853513be24646ac89d8917b15cc45e4d818a5246126bec5fb13b535ee4d281cb13a135e636987e10a5232ca6b1c3231ac535de2fd89ba9ae71f743c181cb23ce030c2ac4d7180e6099a6b5cd830681358e1a6934f2655356e10c8d430516099a6abc021023535563378df0853b2ac414e4c1582b23054161471f8a2605ee38f817a8e5304343944d4b86421d1269bc10d1a6d34fe0e38e4c9a7b19744174d3783861e12693cf7b16ad312e6258b0b0386273a68bc99d039626aa56fc16f1c992ace5598ade98f7180c2ff85fb012a104c2038ec51db635ac75e8eb305064832258c4670a6a12c2483c907171d04ae2ff812a8b7f14942df40a78a22029a575c31915d514de0628536986f147461b4b9f8a422e7a388c64918f50bb61768710814b496405241938566064a393c0b90e4d21b635c886c9a0f1a3443645e18c0e178242cc06b10b133e60718bb28faf14843eb4ad78c0e2b5a57bc31715ed3366303844a999f181483442d78d520b5a666c675238933263008d568a6f0ccc95f413f827e14da2f0c3170bc1328e266932c993317e47b84c8f8a3a419a641c37106f6126a195c201040a076c1954bcd809647aa175c029272e0bac1788c4686a70d4c35b43bf877e2f341e683c9078a38b21dfc3bf19060f4c1e78e369907450c1ea8e28877f0efc8a2485f90be445a640c52109ca159a63dc64f0cba195438746db8232045c36d4297852e0872625c1c50396268a2cdc517071e13442cd4c3d8faa09c23cfc79f22cd30b62988cce980b181c3804bf986423ef25f7c61b18a92fb62968cce97ab181c15987d50bc12e9633a832326c641fc3634b9f89ca125a3bfc4e5026603d408088a48def1dfc37b8496971b148c18c8cd9073d140e28981590a052dee291856e96970424959412b8a364672043c51b010d04a6095812924952cf63329020966b1b54319835c96371a6c8b54b178c0e4692583c51d18f52ae63338cc8877f0efc8aa43db862e0f6a240c11509012ade0758385206a20647988816929b25347064a75a0c23f3c0a08e1a93a717e43008a748dbf1a1c17a86df05f116062c08236932b081c13348e189de116427848d58c062382449c491236920e603792fe80f701ec46a8e7482470b7c091414f825a053a417c2f705f20a5c0824825a0723e940a08de8903b0a5c10f47cd87ea1f342f6480d8ae640ea382c1f51f8d054e0a987048fe7472c0e847d58402081430393908f970a6c0de86cd0f961f543f983190edf1dbc0cd47f3853606f458d47d580fa0d023e5c52312711e5e2b986790c891896342853d0c4a1b3a3c9c66d259901ee03d88d51f3609047d8475980f608f40aa4741988e468a39acd3d0e6a0e1c5114735871e34f2395c51d18791c6658386d28e2306e414b833a8df3065c02281948dbb17fc2fd8ba48c33320c38945e3808a26522dfc5210c32178c2df86dd0df20fd438c871117411c662738b3d0e2314ac0e28d368df32cd45c746dd8c3217ec2df85210a1612e436e86f90e31053e086814f0e220b0a38ccb7b038a11442858cfa8df31be42958a4e8e1f311c1dd46f988ce029c3e587c90f821f748f98b9b08a207142ad46dd8a420f042e784f28c33178c2df852109722e7c5c68bab09ce2d2c22881c50a56156c3ee87c92059178e2df85210bc62e7c5c681c50c32312c3ef461989721b2a2f1c5bf0bf6142c82c45bf93ba14842f189df13920fd42df89d28bc727241fa852113a6142c25c84e7190226ca2e3c6030bfe2a522e0c907174116fe262866f17f116ae3038892888729042ba8a3c887f00a400c811a8867044c08689b4885f1364395442b8a5634da214c839162d105e328865f05ed0fe687185770fe50f6e1598358877f2f341e88e38877314442fd83f5082e029a150c2a1156d0ede28e811522ed0da6304859c86c70c9c09684cd1d450b361148176854f12fc13e429589e6125a144d2c9032109f6231838f0a3611e2139c81922e5085e0de854883f3197432782f483ab047c5dd41d186320d720cec8f700323fba01ec03d1a7d05762db8d1a81b3074401a80d903f21cd437c4105a40e0862081c371180900f601e83da81cb03941dc403d9aaa00f46a540fd8876158c2a140e98d9a05aa06ec103020a0b3201ec0dd007a39b407e8e530536397c14a85c0807b03f472980dd007a396c1468e5f0512170201ec03d1cae3974170827c807b00a401e84290866399c1f48e62807b01646ad815d01ba03f4729806d020203fc139802926461d64920803d1cbe1ea472a403d81920a4c72c81d5007a03a4731415d81fa0da472940e997de2fb40ce40dd820203fc0148bef17da0374074815c833b16ec1df40e981d239b4010801b033a037406580cd0b8e397c10b8e5701fa394c13985a908660d8a074c2a701ba171c72f810101fe00a45f78bed1916167c2df8e6301d2008400d819d01ba032c06685c71cbe085c72b80fd1ca609cc215836386c60da60cf8e5486c701b441282c914d5) (q (ReplayFast.packedGroup 6 0x119c53e44df98ae1a8437540b19bae02c44d6899d09be345c4d585fd0d0e0c14279905c8bfb2e342fc89ae8163024434f8c05016217f45368d970c022c8c5434a6d9c0218045368a8718f229fa700caef16862cdc63cc1cb18f117f60588d890d3e02446028e031a2a2d0a058c69f0122301470080b1150217f45a04e019b121f8c40c8e010d0e45cc5798b8d1675375e7058e230122199c6eb8e2f0bfe38aa717c6670d3e0e8c2668af3150e40c43ad8e2d8ece2fe2715c69f0746380a705ce0b1c4726c44d68e218cde13347ea4e0b9bae17fc7058ac5099a3802705cdd70122199c34f83a30d0e388436986d10a7e188c7054e21866e0ce4705ce030972382c26689109c1708342808b7a9c07400c4908a869baf0244333869f0746315c54086031bad38064908ac49baf24845a1414f838a131c0a74dc182b22cca6dec7e50fee34ea6d4c36b092d137e4d884df1355365e5a184df166d360628f8517135500fe01f8d81206e05147c14d81807e37026b6ca23260e289a67acff11fb6100c7f54ce799ce33d420484031d9d33d688684151da5339e76a911d081e443a469c33111a6213a66fd249241e32fe29f86d2993b074405f8360905714fc4154c6d8a7a14fc634c3330c6d31661c28db698af13345a146eb96861bac5964beb870a49fc9154bd9899a2cca5e6c4c7171b1f8c6b947d38f2e1f4c3b283851b7a0b0a48ac67d12291e0619081cb0f023ef2591c4c524410afe15f874090571494415802f032921260fa8a869057149424d882b032a0124424920e964314fc1ae890f856e243a58fc6330da9259611385dc921f0fac3eb9310916712fc4d8417395ea2dec29f8172915f19bc99f48ab81c2025a453c5fb0e8900460088da8914300446cb489980222f3236dc0110db522560088b8c8fe700443f9489180223272072c01101c913ee00884fa9107004495d4861802231b20e6c01103990db6008836c8833004420c42b180220ac2427c01119bd21160088e708faf004462b4079802201e23dac0110fad1eb600893728f43004462c4641802246b231bc011268916be00893088b37004467a452f802231a2280c01117d509ae008826a883b00445ec4173802205ca1f5c0112395032e00880ca805b0044016436b802245ba194c8dd1a610a9e1948a2684fb1b949228096841b004434386d3067231620a8c51b071e166c31f86411ffa0542095c12b23f107de94f8502816318042fc8a84812302c40488b1f16422c942338d8107ea14440fb90e4812302c4106809121c22cc2048c38f0bfe146c048876b0b9e2d12106cb2d08ca083448c8529230a2d02106cb2d08ca146c59f8b410aee08346c090e4841b0fd42fd87ac816302c45968b1f1666043e2ff851b0f4a1ed415340b18a2202c42ff810f164a2c9c1fa880b0f9e204c59189190a521404320933e821f043c48c8529071e17fc1728b4926620ab20fbc60b1f59043e232838f0bfe1444087857505ca0b1c07985290fd6182c36786690f41043e3b58b4481e70fd465f40b18a222c845a18465168217ec8c2852912322cfc336852e81230e3c1fa82e5258632fa030c31706c1017e1cb8d4d09350176593838f1685014e0fa89ac803f40ec73c827c803b339c09940119bae007c0088890803714842784011802225ac44a4011803a006c0088477024100767d0801f115e224400e890f00be01741aa80530122225403080b10c964e22048c05d09c613343624061915e11dc0304053921e007400f88af083a191c33480b1109e18dc2908895021e226200ec01d00a60fac448405380a6007c457890f063237e457a830706ba14a418f83311ada22ca029c8af00a60186430884f112a14744b24053803a006c008811b003e148444883e70939007644885d700c222444578845121e02440298011003a228410288a723ee064c33690350ae6182c1108819103e205c3ae87710fea16b42d7831505820c3c37380f303ee0dac10640919106200c2eb88a080c322bc44880910bae01841f683850ce21a4440c87e711420b1c4554df5a23242fc2d4912a8123224445786710d22206425c8df50122225409588a09bfb17fc9934df986320d82610c317167918de31b8c209bef199c477c52111dd02c6487841d016200440e983a325912456096918680f724545af814500f537ae3048700914f229c2e88890921f243c6eb88ae86970c841a5916c921f4dbc4874de7863609a22cdc5ff0b35248e2ff876a921f017400d8011121e11dc6f3490f80ba006c0088de71246243c6fa805d085204246aa4923921e375c4918deb1beb138c00f4deb80ba0a82165c2cb1f95379e0908bba921f375c4878fa1021201746f0c2a1097243526ecc49126ed36fe6df909a9baf176c4484dd58d021a726e7ce031c66382a6dfc5a9214136f6084849c92d714844b54db18a5636c26ddc66d0ce2280a0f4cb4103d22a026dcc22f14d62552257c12d095d30463508c109b6f149424e46138c260b4a65fc2c702eb32fc6f5416f82de05d40b88f2482df00f40b78ea4813b02740564db584763ab21a2c6cf068936c623385029b5f01ac0388e8e9b5b148424e4da9a2de126a6d2c6d10a95368e24591949b43011c1024d998a2e48126c8c45d0c790b8e1718660985717fc61541a79b22067c0d38f849b233fdc7bc43a5874a) (ReplayFast.packedGroup 6 0x272a5f5c69510321d743f3857517d60b1a5ecc10d17f2268a5eac60715712f3628b923a97934a5c4904bb78cc20ddc2458dfe973724ac4904b918a3e14444e249cf8a3e273a452d397266611cc4524b5194d60d6a281c4670a6a140a565c4c5097e2b2a5a2c51f0a2225e24ddc51f0a3626ea5a1c43b087a0d1236bc2770dad269e29889a6820f196c32e864f020e06ec0dc86d295bb19c43368adc968317ec5c84a81862e181c54081928c5b02cc19a85ab03a206dc31686d4967f146c2888b5096431b3459044d989b22d9a566cad909a22b3259bc5fb13012c463028665238529c628b851b15950d66183835893a7274c5388b10939f145c4e749938a36147c4c94abf8a362afa597c51f12f929e652c8a0313de29e450a4b2d950209a2593c84f19152c8e467800a8d27180c2fd8a8482d705ac2b54153a02a1a4c0848819032a1dc40a9426d81c609b253cc22914f12a2e28d851115152bbe18d8b3c959f326c5ee86ce81c303845f84ac7808e2b3a562c0c500392b0e19b86231d092b0629191c2957f147c4bb4ab798662832417c64f0cba195432d8665105e03d409980c503722ada55ec0b51765237625f88dc95770d4435b462ba46e18aa55bc57d043207e2543c5fb16a52a0e0e3855c95032edc1364a7f8a562e6a53ec28b044529b62c180f894cb1a1c19c8cbe935b118498540c39966030c8f1483d8a2215d441e49ab8672246a4d4cd431a6609a220bc4170209269e6ca8b7290e321c403e499d862e2f524b2c68d09e5029605480a49237115422d80ca91bb131451748b3866e032a44ac5fb0bfe2d02443cfc902823852424c2691b4209b2415c015011e362a3fdc8f9264e26d2152c2a5092d1fa655187e2887310e43a0471f837a032a37cc8c308923152370c4670cef144c60a46458a3a143c4e0462b81ea03b226fc32f019511ee231811511ba11ea257c6410cc10e7e28f851113510c161b18ac5060a26c40298b4d16660c9c28981591a190c161b18b43158a014c5a683270cee0c1459d8b490bf2137c5994305860a014c183839e88ff143c232847f05850c161b18af300a62d345628305001a26c2182c36300a62d345a18ac5064e0cf42ff8af30c560c146828c05109212ba315c363164e17f628d91068b4f0c7c28a458f845e3f2a1cfc3190a4637e41cf916b19ba06f40da88c900fa1be447b436393f20d8c0298a2a894304b425044df8a5a4622151cfe9112a2bd2058c8b3134d020e1908323158d014e02980b10106024617f833118aa18c41af40838106024402980b105460cfe333852109ca464c19f83510b4e475a19fd1930d3e2f1429c862b23aa246a153c51304521f1a151ca2103d307a44ba41f7821a05640e2871e83d3053c4fc40838122288c34f8c050a4a27940fa89f9143e289c33e8082816302c46b689e481631a7c0488053180a02c40f4867f1b02282c51085ff179907a650f869f180a173c4ba851f03d214a451285730cf2119c1538c3883d343943178c8081632bbc34f8091180a26b45968159021a070c38f405380a602c44d881e9150e2d0c4248b49045207dc6e083148163014c0f48a87168602c40488b4910920a8c19f8ac4854708a40fb830f063e089c5a385250cf62ccc041c2290aea180404183f50ff6487c66941f78aea18043b987750fd21b843fe858f1992103c2f941e980a607a459d8b4301221a7c6028b33136217fc6d841e980a602c44b28ac5012219f4333852105462d0c599884908ce2d2416085751711014e0f485ff09be07dc02981e9016217f44158b2b0a321912415c0910cce0a8c55d850b253917f60fb805303d2024434f85fd1656145c322d03d14f917f660289a883ef07dc26fc96501610cfe62a80910d3e18ac3e941f78a2207a402981f7067e19c46c48c06867f29942fe882915861fdc04141f781620244333869f180a0a8c28581f702b20acc18b882a83ef4a744c8405383d202c4029809103ee07d416087930eb64b545978227063e0cfc59841f78cce14841518a7c80a702c44b281e9133a024433380b10a420a8c33786451356014c233815903ee137c6c38b4480a7014c4d78467110d26ae337899103ea119c0fb8cd115811916337898714ca119c0fb8a830ae619148ae84b923e9137e2ba822909bd25961988964933b024433380b10a420a8c0f4899d135629f45ec913a935726ac28890029357413c532499d86323fa41988b21118507a60f485fb16811f4e3338f7483d302c43e98b37133a2a045a082290a2e07a418f8227167e32541fa8b2c933b0244333869f062e0acc60282a3165a26b42858159105720a496a8311063e0d723e9c7d3135a19bc62b8d9e8fa7024433780b10d3e301418c8b2d1502315c2338b4104520fd46698577167e186c48c8c550a5220ac55f810912291f1e1fa846702b23bb428346458cde15cc3e9417b8ae619b455b40b18162147c058864515e6070c0868dc102f5191605885f5821a355227cc7c70a0d137e6338644816302c426f8d8109be02c404884f90bea145c59d46eb845234ea2fecabd0a1a2aea2fac69f180a200c53f850d14f913e626f80b10a2e2cda26fc0b112ea137c04886670d3e0e8c2fa8a8710922d2459982c104521d8463a87fd09f22f222fac0910cce1a7c1d185fd0d4217d22feca850cde45cc2ba88170dce)))) (q (q (ReplayFast.packedGroup 6 0x3c16683170c122cf432b86550502017c1b480ad11d2489c1488293176602a42a742cd8b960b34007868d0c0a19942908069060e179c1a9863b0ad615bc487822f09722b8c9418bba921f243c6fd853f163d0b362e582cd0a421a3418385e7197a09944a4866f0212196c24a84b920290b363468307001e179c302866500d2216c1cb8593059a3724452868b029210a26e4c5211b8a115c22e884f06bd0b3642d8521001e181403484b90cde1a3c40c875d0ee23724161810d12de26144b882cd130137266e2856308ae18bc22e884f0da9371631e8dfb1311223640d9327103223e444687e29b831ad41384d819b0224825f8c8e917e202d411b4af795ee2af655e82369b7b175c0054b39935e2bc469f8b389b63025c9d3827c925b180c94d892d0bf62a62556caad12412c4e5898a0c9b5f19ac551933e9b57131c939442f885e24826d1cb81014e2e8a6d0c62f077d367694d8ee10d25204e0398b5f069d000e5ad8002885f204c21749898c6226226c7c6871b1e3f826cacd950cc1365e41982fc9b2b07ac1b548b3867222ca62bcb5f18ad362e359863d08b217726c4cb5f069e279c4f285011dc1361e32d859d09064e126bdc43d08761b526b6c983011227ca4c4c62f01ce1f5a4c3c9891d6a261a6aacdbd242534ee58c83f516091f0e33e87c28e07181c3814d178a2e4c02508ca13142205445064acd959a2482686c61b0ba24a82313c3330c4d2b36566933e9a0b19c47224d018a3e14444e34cdd88c6119c4da44bb952212ec54f4ae192de14644f547cd82b2119c3e649698aea15dc528492394d6145248dc38f12451f0e3e18f4c91a30ccc19a891b23ed066e33e867915c105160cd8145032923162ba86e68e9b1d345bc46198a26186202eccab00b921ee34382f7272a1b4a40ec96910f62344462893e8e3308bc38c46bba0f2433210fc21f103a1aea669c5e30add33467d4856a9707090c10486d096e308bc36949bb82ce06d40db86d28407080c78c8dc5027a3e223fdc9bb0a36206440d87fa807b04f401e4acd8cda19c4566414580922dc2069cb831af5000e6e99051210a40fc839906b01a60f1c0014143828a05340a18d9c828b37240a28f8c99933f7c7f383c71b5532fe265911899634e5c2144b7196e2066a5accdc716b241525b8d2c90166483a5b5cb6d16d618345b84a8d8bfe2a32474c8e904d132ae1c4838716c92a363018a8c9937180c7914b83838a070c5864b59878e415a483d369170517062e0852b120d2526302859c8e0f25247e04211870e2d620d0c5990bb9067e0cf81a1042248dc383411d892204725fccbf914bd05e6068907d078e05e401e8c9b02e23c2a37fc431084e38da2f2c5e50dfe3d7264dcf1f078e3c8262bc96f13d6315c4f94c959fe234046d345798af220ba1f4c3e90b913066302857d0b392cd64278b34927724ec60c49c98a4246922c6c58d1391306688c8c191c2d322e6f190ab0796429a640c599077d31e619984fa82eb05d49094adf8e6e1c541e1871690bf217c56f91a11c2924ee49d8e150792384249dc3cd1275313e17d8d1b21c92fe61fa8a42939327248884bd9825a27ea5aec6751abd2b7e89883c31c1d2b2e06492d29393385c1e3911882af0e1c0ab49c39c82374a1cfc39f0cde144428f89c91abe270a4c5c51f0a22262a55bc66f22c92a3e5ab8adf05851aee14c86d083fb07f435d4a859596248223ec51b08f9285e5478eb5150904ae25f812a83fb07f400849e3870a15c42ce49ad80ee01cc13747fb8bf61fea4b9c6071d312596891863b21e11c0e4ad852f0e06032a132c6b50d660992446c517137d183e233915c869715d42c492850dcd0c2629891da81e70e3c079400f899a003c5028309001e19c434788170ece20643ae8bd905850c26184860f0ce21a3c411878910321dc43ae800f05820d2c4f84799a64e2902184c60f0ce21a3c41087e110321d74007868d1d621e6418489ad0bae322c5ae929116491e66338868f10321d74758800f0d1a0c2451a8607063630cc55b8a611496497c529460f942e003e00785fb0d2a206c99389fc801f003c5f586710d1e20643ae900912e5003e346860f061225944d685d700161ae42e5854d0ce21a3c40b876717f2003a2a9cc4f0f3218f2007c6710d1e205c3de8767103e1fd440c875d111a223c4f18a1514160b040f785530aee45741d683b108d2003a4d6c6650bce0e8a4b2c965252e3202430c119022e21824b2c60f0a4a172c63c8965135929e6627821d0f32107a4d6c6710d1e20643ae881714f215dc8ae89ad0585259630785d712c9322e18d8c678a4a319a63cc68d0c1e31e42858c818ce23f6263cc31b18cf175c5914c578a322482307c60f17d719c43478e2d102d2d4e18d8607156f179c55c460f942619c42fc933f0a162fac55b453b8226435223ed32716a511ae1c6847c85134b6c671933301660a22007c12d1f7a12d425b846b08ce06c4007853a876315dc30783b10b5930ce34f8c04934326840e18f8716110dee1bd849482a313440a844b18cea12c20f2c1d903c90dd61ba8da285af1a9c16b412980da36ba02bc05702510fe630683f895af0c5c56b47cd8bf61f323acc29f0eb1254e06d8caa83cb005c0f2412581b6049220cc51112a50a16039841880070a140014c158a3632c24d0c9a10396) (q (ReplayFast.packedGroup 6 0xe4c1cb85f7050217ec1db8483092210bc039803b10e910be343869f0cca1904209c5930cc10ede88f8413080e3b5c67c9122873f01145f843578d2a22344e78920818717ec6258a4b0aba2bc406189ae861313341848357096626121abcd070bf6367c4ee43099a0e1a3c411878910421f8440b87bd0bae00041cf83570bf62ce41848479075a12c41db439f885e195404a8605000202c4346839f157212fe185882e885f18141cf859c861317ec1848b0a876f27145bb8cf719650e7e683868f103e1fd42eb83b7073e31c21dbc5d70c0a000434682810616485c1c2868f102e1ef440f879d0bf60edc23c842f1b3e26ba23cc8230f1220643b8875d151e275a217d161075a101c88a43b7962a2bc49c38b02873f0e7c5c842af86160aba1abcd99126d025655f8095115e17ec2eb9330812b22bc2178695103e1e7405883b706ae0c945618219046e1a1c3048281137617ec23c840d012911e62fd8b69012a101c2eb9161164910be28d84bf076e182434a8819102e1ecc337846323720e142ce85710dcd0d5e26683b71a0e18240008abf06ae11e4543842f02b235da23ccabf0d1e20643d991b9070a16742b8868f102e413466e86e6885f301c2178d2716dd10be2fd89a3209a2be21dbc68d0a9e2afc49086a122fe4a6a1abc6950ff62482166c0c92415089632d886104490abe32d86551a7900062eb800083f314042b74001899a0002028d3210ad10006058800108f20142000c00102cf1a34005411d8a460c6443840018b9601441598051016211e402886050cca059c08e850b0bce0d4c02880b10002059c14f868d10a613cc90b82ae82cf1814332835506ae304c05686b70a16047608e866b155904761668c06800307e429080510c0a22ac332811d06a6195437d87090002167208ec0b100a207e429083b719c222ac429811d09b610bc0b3863b036e15aa26dcd07059a31cc40f881b0fea1e62217c03b13090ede1aa835709b50abe88c8e1710fe0f2c4b241f980a20acc02888ab01620edc21784790d1a07e427a811f0c0a16741248f570a6603b4683886483f302c402883b7085e11e408f88ab0cca1a343028325055e167410c863b0caa07e47ab83530a66142c14087f890cb1a3c40c87b3136e402c4c3485386b61acc2ce824903f110be34683b701622524327805106aa1954332865b14fa197417e85331156047c42984f501da26dc59b842e90a71a341db80b11292193c02883550caa199432d8a7d0cba0bf4299857b023e0d5c4558cbd07fe18c431d850b1d0a1fe6278856d01da367417d8937077e26ca1dbc385076d0b3630182cc88f318c462a40518b9601420b5c52102d50146346805108f202c43fc831711ba182418b827115ae005c60c926119f24bda3fcc0b110a61fe4198835e905f252441782648a93152432c8d8c90a702c402886650d1a181457d88531196219434f8ac306621a1c46186f9137613cc2a191a9042606ec04b88d50d8a088c10c848b18312376198835c91ab31ec62b48658c0a214c465868d1b622192465c2330486107a43fc6931b0121962798d0716be2192429c60501620144332868d0a421fe434f8ac306621a1c62a8a650c5e15bc6c3822310fe15bc08e885b10a6371243fc949093619746cb486593160b3499f47f99a0e1a3c40f87f51032206c3fc86030f33341c99f839f0f311fe6683898b0fc60b366cf82cc89b7181455c82810159014602880b10d1a002c19881d080a3136c02845f3a6be4e5417940518c0a1a3402880b109ea0c9411a87f90be6315442d86e50132006430a83bf12ea28746478a208ff336c42f9cb5f119a4352028c68d119618143fc859d0afa014418b88ea80a30a043fc868d016216742be823500a2005404c84f10be62b0c4618a651b1101463fc80b10b3a19742be805115860cc410c8d8e80a3047c2ce857b0afa36c4028802d10ca326c49b887e8ff31a343fc88cb86320a4a3fcc60525321fe418b8af704d11fe694c80b10d1a216c3fc8ac318aa299411884f1102626223fcc85b253208d42f9c68d09e22d7c466935b13e9153e2eb8ca289030cc41ad43b7957e1a5449088190f6624b2058c68d01620edc00784798632319a1dbc3b70162003c346832508f212040c9447988f2172c1db8a7114d22b3223cc0b10d1a11e418d8c67001e11e426dc32515ad11e6058800f08f20c6426d45378a6e08ca26dc68d18cd135668b933e89a31a346de44819b7a14dc11b4479876e4a5c23c85fb11ba345223cc3b70c0a4a5c94e92970ce24a6c54e86030d22134454c881908ca1ecc91589e308f10ede058868d05260c6400742938c0a19944b08dbc8163133400783b7032608842e5829301624a4c34788190ff21d7416193470bf628cc2bb85f307ea28b21dbc5cb052602c494989770a3e1a3c94d933c816312fc14980b11326172c1db85d7119604541c38990876f120440c868f0cda0edc4cb44818f6612044b8436988ae2cd2166c5fb131902c614980b10bae19c434788190eba3f743d98eb512e902c634684d5059a175c05842cd8ce24002149c5d7001e0a4c34680f085270a4c16685cb1b76366434888190a9e136c1b4454f953a1f8a166c5cb1b761a3c40c82cd12de23e44f842cd8526180c6cc82cc86d328844f288d512e90b36490929d13fe136c4fc42938a42) (ReplayFast.packedGroup 6 0x30c74e820109f2081436d91f7042a0fa2155c0c31d3a080415584f9133a2a9c04684de91ab08cc00748d190fe2532466ce131c3213f46d947578eae2a7c3658a9a919733e42be486783ea2ffa15fc2bf23451c662278ce88d8b06e438c41dd8baa014a0a5d2b903b904fe4d3890680671b140a58867027e00ca433c14b10ce35d2446cc47159d050e0a18aa890ff27dc504487b8c660db243ad1a9273d0cee05a80b306764baa438c12d13fd21b605a8bfa90cb0a348eb413d9e4a374409e8f948f331e641dd486180aa016c708485385f6346c36746998ca21a62422d0b90862430241ec3ad01123b92074ca2914b635b426580e8905f07841de8d1b16c11fee27391ec82df05bc802816f1aa63c423fccf43273a475a2bec6090afa07ec2ce47f3887e3b62257c6870d3e19942c984ae8f8f14c42aa44198a5610623d1c74306ce152a0f2c6050492079410c47a18d0632323cfc5770831155633a91ab0aaa357a257c39709060e4c257458b8d12162a0efc60103bd120618b84808de314c433a8cdb0de10bde0c6921d1a660bdc06281328f3b07d44f844178d06198c20b82f28f3310fc6414583804e0aec43d43ff803a160c099437f86fe0ffa3c9d20313b51d5e54f81c5131d1b1e43686c681df1be407746fb8a4a1b9691b883303291a6632d865f0d311b8628d891a8dbb0e243cf88bc8c7f0e7424c460387121d5a2fac463097a47622d7c4630cf21e8a2d3cddf1755162e8a380f5031915c606280c70c5114ce03b8d7089eb0f8c2e442ab89f222620a8c1511a7105ce27a82ab02e513e60158dc289eb3fa457a8c6d03a10c461618b4b06210ea69c583a9032908ce34684f5056608cc10844f58b0a136e10080c286af0d5c34844d9860e0f6a26ac67109a349ec25944bf80962b9c08d44b38422000459788af000208442fd85f513a90e7e1cf844a855f14d415742118bfe12cc710866f17221a4468c8575042112ce55f8e20896304344bb447da67e18fc773447b892e0a9447384948653044c19443b18cf20ec223cc69f0fa510be28984f887f30acc54043698a3a11ea0b9cfe902e50c9633a8c2c82a719cc1fc40eb871203aa0a8c3c71a5d030e0a881530186059e62a83310c620742061c00102a2054c34681670c0e0acc7878aeb01860cd419987d709f6234434285dc82cf059c0008aa30cde13520b3c15102a63fa40b383310df229943f94167800205440a9868d02ce3fa418c8b210649059e7f48167066a0c64192853d060e16ba192cfe90632232422e836882cf089c192415382a605440b38225866214520b3c68d01e2054e0a88167118614a462a860b02a608940fa9239107a27c2112cbef118614a42c5879313ae2e1408686e082cf059c0a9800115463664401929d13c1059e03481510d1a08940a9842f063e059c0fa93070f2629620b3c9e1128a059a217c0690d1a054400083250c620d66183835e864b1b5429e853f07d6362c1ac42af88ce1062112c6270c4a089c48c861b066a1404183884482a700044f68a53165e25f411487c71479054600082af02a60c940a882250dba293c530851723ba24843ab8109082712e462c4225972a4804209415182a60abc0a8822488271b7448f43579a32084640c8817070a3cc20a9c32502a600041084325864a0abc4c285ff0a3e22ba192c2af0002295a112c2af00020892157c1530326088499588190ee2169c18742118d1a0c5c30382b3042245ac28a8307065a0cbc38185dd0c3a115c31e4233860e37e2108c5231fd2181c22c85150ad62bac13591f682a7054c108880313e908460a9823300020abc98e821113d50abe98e932b10321f9c4b589e5263e27c2119c001055d054e000815314ad08965b3851b16ce13648bf416b8dca05ac04b415380020c941ab8225000208cc335896b0a4a0c640008a2309c2054c52943578cd62a8c597933e864b4cac40d8aa3264e2a52176c8550581054651c8151149d0abe551932b103208cc98e89e70527146c3f142339462146c6d74225948e084628b8dae82cf40244b740c386320d62058c389042102be4dc81f5119902560fa89ee8003172c2eb80c30d3e02bc04a80010d1a02c418d8c0515de0c9427a830b19b2063c59440b18c0a02bc04a868d02ce319c058859d04ca0894084892b19364772058c0b10186059c5618233099a1a34000830b072e0e4c06180af012a02c4343869f0cca0a4c32084f30f5a164c01381eb176e21ec17684288527326c5cd4167815e1a340d7869506ae1a340d785fb1791030e0b38094815f175c2668095018602c43468001015e1a5440c8771052612fc56185230d3e2bbc53282af0046008415c8219251e0c7c499830e855f0e4c1cb868715861a7c5328665076e19042418412815f02c40618a650d0e025400086650d1a2b0c6b784f1076e004c01280af199e018c15743b78a4607e43d0435790321ecc50b86031036206423e87e286134e542b440c389a2025626680c3012a0d5a074c3ad1dc902560588001012a0c2430286650d1a299447784bf072e0c7418580e90042046c0998bba81d30e4c1cb86871ade29942908ac30c0a032c2978641085e11746c884730906159c074887a8187133434a88230f1220843f080b106121a1c00085d701860c2404a85f701620004332868d11de12fc18586871376))) (q (ReplayFast.packedGroup 6 0x296c00591f704a50a9e000829d83da4d2a0e4c1bb0065048e29e853f07d5022630583fd0c0a18f46c885cb08ae15840e482a718420224000873d053a18142eb80010b3218f42b083fd08ae0a9c61085cb0baa24b42b192f906be0d2406281bb1a660c1c7188495024600ca1a4c605263218f2153c69f25f202b2044c60b0c0a175431e81c90bae172c2b0892d184234049448b8701110a7629f86df11a60a7428040898c0a175c305863d0b9607242b08c2106fa36442ea892d012e296c22682530a7e140404483330da20e1463540898a5202244ed83b9138d022652183fd0a5202241dc8aaa811302242d583051dc5094e944825317562e3c4ef82a7155d094e3068b8b0a06276a0e4c60b0c0a18f42b184570b9617546c885d707fa0724181800f14b6094c29f81e10aaa00c42d490ed20ae445469d834921fe166c2f8d0d30bd2297a2aac5cb0436009c09c82a084a717542e581c9001e175c12983e886fb0df490a8c4284a7003c52d85290aa9072630586050baa18f42b084570b96175c29486650dbe002c0e4854b018a06f40dd85f104a64c5c69982191196099a129c2530002296c2aa83e88393182c302863d0dbe115c0e4860b0c0a36442ea85d70c7a1b7c005856108ae199438f831d0be115562aa8a5e8dbf14fc561850087030e048cd45458616339a1becc430a8a0df42ce45558aaa06b45c746d98af6167200dc56d003615aa33dc5210ad5194e29a8a628b57296c1d68a288b1727840fa8a008b0f4bf452b44f5963a2e840e389de894f29ac5b8441588764be21efc1c719961a5418f8d7910410ece027839d09ce35221c8cbab174a2c62186c3ad13610bd61d681c315e50ba60a38e4a850f1ba470d4231a65620643ae894c820320cc09981010931076e1ee9216837319b433d41718f52254c3a8412588be03ee290839881ab16ac5e24031806240e2045c11f023603ec24a406781ea3762018cde9028e05344128f39217e03d40188067272e04cc2c580c717820de41de90b721760f7c20190bc80cf00c40a690bf12de051c79c882501ea022c4b28067023e124485b811b087e011475c840f082a42ec7f790bc80cf06e406380f51bb242dc42393970dbe0bd433480671d7e4b8475c840f18a242ea033c1b9216a031c062900f108a430424780671d72065c207831b061a372c85d406788ee05b40dc90b5018a42e4253830d024a0d9401b81b9216a031c03681a501aa01540b883b303b61bd403341db83b6421c0158365216a1e341c8858718a2348436c90bb21660d7c9b64171a54e4aac13c8d212165022e91b88248063053485f896f028e3ce441280f51982330c329865d13163ae44c682e9057642d46ec90b709ea211456289872182069406a8171216a00c402a830d00d608c410382392186022c14392ae89eb48dc807840f21760de43a584f5040e0c324c6c1471e724ccc412498b92de051c79c882513164ccc0d9900f037242d40628045218203d415d811b02da0494186c30d215d049685a82310472093c859835f069204942958a0e9317209407f813292df40e44b78de8930f48dc807496f904a051c9cc8f3892cb20940a388331e71258633f90e517e61b423ecc1f50fb1253647282c0928b06ec32c48a18b3622846d240a5815a029493e85e68ef3067c38442459926483a0c0c24503010c3e3518779106207b48c5830f053e08843e549378a3a43e22f8c5f10d6d24ce29183190bc22b1c4ce492d96221772482c1131822241233dc67b0ce62ba2495c4cb23e5247e06383a308bd1c7e21d871e92370b24096869b1206222c9998e3920e6051c7b349038782485c1dd81e100524e5c64a488b8d363f8a3e5c6071bcd106623384188f1f005c61143f987f21e3c6e883c91ba51e3e1e583cd21010fe68388dcd07aa41ca135c26b00e61f2a1f9cac703fd0d8e91f8a54860b030c5fc40a980561a7c18283630f1e02b4054833d244e1e541f984f9242a1aa435385d516460fe23c7c019005200ac8d9807917ea2b7a1b1c6a519e61e3c193d18d01590c161b1888b060a173c4fc8a250d3e289c515860d064e34a4481813691171aa435385d516662c8c4d8815911150d8e35486a70d1a0d8c591888b0d1a0d8c35486a71646287c0ac8974920f172c9d348ef88ce14d461c48eb864e1282473c69f1bd50b3e167938c91cb07b406144a39916128c1ea83c91bb923762fd90e28f5b1e243b28779151d1b6e5798b33169a26c40ac92d68d8b2d341918af28993046c5dd447da5b60a82209d0bd222e4ebc89343e9968e2d343068b4885330a642dc8222855719fc11786c512a9046646a868902310856027804908950516292930d1b6e11cc0a241198b0a046410a80c3009e13e42e8839c842b0854346830b16a604641c28d170bfe11f208cc2150636181c08c85250cce3d6c24d42158b0a2a8c08c82150556144491c42ab88fa104c49042158b0a2a8c3b441198b0a046418d831915461da4346830b02120854113935b25f908560848bd11bc1046610a848b0cce2354346858505560c2c2f3811909220e1408485250ba214e41ce83711276239451342ab822e046433383e90c3e1874155421591aa14942c2868d0db6125432b82150186301410042158a4a125423886570232199c1858699042a13243d646db8972042486a43e98232) (q (ReplayFast.packedGroup 6 0x12e4286852b11bd051661984e709c62de454d81450bae2c145c081cb0f0207d456a875f05820c7c3b08e850ffa182c3758b8a82a7139c27184b92436054c0b28b79138e053c56a8687044a2e34582416589ce138c0a9816b243612e40b2416b81a6089407841658fc61f740b2810d0c31059636589d082a7139c271921b0972054c06981650fc6202c46f87dd0e421d5c29589c7021a3cba0b2d21b161a274454f810d0301054e27384e3243612e43f188290f4a1efc3ee91d10fee1d5c2e88a5b02a62e745c5852b02c9054e8e684e709c6054c2bb860b18aa05e40b5846710022b6a0bcd009138d05ae7a6936b02b2266a0b2c7931739054e2bb82290bdd051627384e30bae30cc18c847917022a6c31681f50df62e2c29b80ef04522b5409682011f35048e9338f4c817702e4077876c814b20fc914409d86320512044c3950a422574271804b0115017e148922304d1011e535835c803717546de40118022006c576800080231754008854e803717542eb8a290baa172c52d83ad0112011c02f863b0bae175400d4063a66e0c1a02fc05f0bae172c30281e10c79017e2eb815c808f00442ea85d70112011c2b6856917ea148c03180010b32266404e805f194645142078ee4813b38d4714840f1acd018e0318ca31c71018e5fc805fa0de05348a840478bae175427880118b9617542eb80890c0a1994290856b0ad207842268bf50c5e18ec25c80110e2e2ae40238063060e017c0528d11013a11843288127246e0c2c668892d139205ac06880bb14b626c44ed89c71c0a277a05dcd070d1e205c3de84b4814b0e142cc80010246290c52f84af0ca60ee204ec1ff1a21018e88a886120ae384488d90ed00e210b40b890ff028e3d2c5e8902280bf172c04485210ad6175c0f0801117ea175418383e900020c2c52183051186194c8a940478b960224290856b0bae078400887170ad218ec3178bf50baa19946a180471b7a018c24284910bc6017c04e83e905c200041338a5b04a638f483b8a290282332204eced1222a103c88540638baa02242e58521008e36f4302856b0bae07840088717157215a4031809d0002166455880a51a2102762908ba903c21c5c332809d024609942c9839709062eec17182f100bd018e2ea80890b9614840238dbd0c0a15ac2eb81e100221c5c55c85690cca018c04e82650b26120c0f1409d94b6082c29085991a6607644cc8d11017603140fe8165251203444ed89df049a054a031c0890a4215a42e58047097200046838b4f0d1d004604485210ad212e42b5863b0c5e2fd42e585d703c21754302837d0022027455c80471b7a018c1328d1103da34cc4cc8473018a483c0bc40638baa175c03183070b960fa41a440638112172c2908011008e0df42b484b900c6341c00081ed15621a3c40c875d1a8a0296328865f08e60bda031c5d50112172c2908011008e36f4302856b17ea18bc31d809d15720df42b485d703c2296c18680631776099491b89990075018e18686050cca121402f85790b3a07b490e835f0db60bd45ac405f8d160eba023c56b0c5e334436a8687052d00462e585d50bae16ac02385d70baa172c04485210ad618ec00883070692003c6fc916b06be0b7c53584c8808f175c2ea85cb00220c1c1a48015272e012c5dd40118b96175c2ea8349002200541be80890a4215a425c856b0b96175c0f085d50c0a07b42ca804b008e017c3288cd103221022008c37d011214842b58bf508ba115c2ea86050cca0e440088023004201cc05c80bb014a018c55c81fb1a221a640ffc3511c6107ee0ff83a3023500461c8859503da0df404485210ad212e42b58bf50b96175c0f085d50cca00442f387b50d3204241c186410d7a19a47c785aa802307b41be80890a4215a425c85cb0ad6175c0f085d507d23444008865108e607ec66888f71b7a10260b4817982f2341c6c9417994b60c340bc8a2887d30224290856b17ea175430286650616230c6de93e50bc60b7c05289c88723172c2ea85d706910d461a8830a86fb172c2eb85d50b320d2600085aa85c7198432083ae83c70c1c0f182e285730b649cb425b8a363eaa126c9db07ea271a0c8c5d70016337c0c840898baa0a9c04485291486172c52d84670f3e297a124c161197218f20f2c57102c102262ea8089017a02e42a582490b9601cc03b860b0bae14a4302825b049a07b40f2826e84b720dc15c424d811202f405c854b0492172c34f80250bae468c00980770a52181433283a310d6079435b918f11d2157c64092691219079612d800103c9092604480bd0172152c2e5869f0026008c30585d70a521814332863d0baa158429c812303da07fc9a581e5804a02f48d1807300ea257c49f891113b2119c1d68e8d0ced048e00088b08113140c04482a70baa18141be85cb14b6175c1fe82fb024614f429f852f049a15bc1a485a9006209242a9828b095e07921a4d115151217c2126c5cb0bae0bec52d85230a4222ac20e80310b52445c88a84091da1048e2e585d705f6140c04482a70692048c2ea8a5b07fa14a41f483ad0f460934290855f16d612f488c424d853e32f412690d3222a17a41c845038246307220ec28b03c90df631d80888247175404482a7024618142e58a5b0cca0d2456082b304a50d2630585d707fa181434f80ad083a06f42ea8d6b0b96) (ReplayFast.packedGroup 6 0x75e8f6809d0126042c999878f087e201c2048123821217342ec818107760a1409189e1107a280a091c12d075e21f473e410b813a048c4bd91ed12e2042c084897908ce14ac48a4123813a25e404985210216042404e91ed12e2119c088ce091229042e04b809d23da25c4049897905120444085812312f622940194123825a19f4428884d1e9a0d4409187c506de1bbc7de82d30506075c3719241041e167c2b985a512fa246c148428992f225c40968efd045e22947b9852b12f5068e94b814f21f228ba049d1ed013a068c0498abf1a621eec3b282f10585011e8f69397008e18aa049c2f1023e25dc5ec8efd272e4b6c31580150125027604e81a389960aba04ec09d0346149439d8b10834702742e691ed1ab2068c1448a32834704246ac809d145a14442ec83b703450a265ec83910521029633c867d1405027620582a3057247b41448c5d013902561d7809514a102766028663013a025c8f686970bb60292205c2b923da0a2462e83190cc63f6c20585251dbe194432f837f0a7233d2205c5db0e690a269cb8923002a0a2215cc2b9175e0804093873b0066301467f42b9a3da0ae457a8b7b081605cc20a8514857304b48f68a01057221c2205c12d024e10262c59136857347b42e782b914050fce1008efd1e6604b42c54047a72e011c00a88e286570cac13843e98776485c76c43db8baa0e621dbc31923da148c0ca8ce300650ebe0968391875a132c4818fe326663d9a0efcbaf19fd025e2ed80971baa0604265858d03c2347204bc5d503be176c5118dd5242e025c1d68cbe86930c5c48941df812e15cc1c2839105861d843f585890b0a45ac55140978baa1a74328809706920edc1c88dd5075e077c52843b78a16125494b43af9baa45ac4f743499baa45ac4f785d5070a0e446ea8d6514a10a8e2ed8398812f1a7432880970a420a8c2ed85d508f5025e8b582a3023e17542ed839123da0e641d78349012e18ec2b683fd0bc90d261af8a6b06910ebe059847c87231a74084865123da0ebc24c85db0baa0e421d7c3af02da0bc21d7c3b7075e044c34e81090ca2464c4bb8b9f12f6150429884c722510ebe089869d021219448f682a3261a28bc2988bd9098e0eba1dbc1130d3a04243289193076e4c3451c43b7a32626121d7c58f22510e4646d8cb0870718ec133437d8bfe2d021a8d07b024613fc3e1428f851e21921a5c85f03010d261cc87350e710cfe31891d7051a258218ac38d12090c3608c8ad88553130c15443058de6373a045c08b09390bde17f85e685eb23e440c42f1822612c207cc04d087e046c914859301f10b165a2851111360b1427285210cfe15a429f833f076e0b8e5618d08858b14445228a410a220b8c16285770886173451f42e38c1a0b462e78a3e858b19d428880110b9e28f451f82c50a5217ac0c08b5d0fde22f2162c511002228f435086c3117220ec20587e7058d0ae636e82af8bb606020c8c191146228bc2e785db14661b740c042918bb206020fdc0c703f5094e33782d081ff03fc15c422d8a1e30ba0cdc66f033508ae2da86a90d4e2c041f9825d12ae06d4416420b8bf20d2a0ffc077102507f618d870283f703245a141e3821a146493141a3a1f206042658a2f08a2068c51b84ed03c6453450691ed13f604b44758a390cfe129c7f881e98c5e21d436741e38bfe07762ea8a30834719bc8df852b145906060c08083143a064694b90f881070604510808302f214940c88a0b0632068c51588eb13f20bfc2f38bc50bee145c37841a38322282c04188fb00a506460c08a210a2e05e40c08a210f0227e434181cb059e28ac029808311ce2794263902f1ae506060c08a2b0022014a0c0c1790022173c5138a2512d218341578a1e82ff02a427b4083810625d450581c302fe28ac0bbc10d0f09020e4ba8083126e2872041c08302fe28ac4ba817909ca28840868dab20361f72041c181144205e48f689f912ea40243ad92d50ec21fac00885cf144628942b9915d08c2064404189e510ce0e146638734810705fc5158083032608840bb4191802222520c0c17923da07a2041c08302ff07740bc4083810625d40bc8a2b02fe27e417f8d37141505fe0c0801102fe28820c0c181144a07b4160875b144615cc0c841818b9e05e20bfc14f12e9020e0bc81dd145606040bf8082830305e40ee8a2b03da25d450e81810f4228840868dab235e1f720c0c1790b9e28940c08a2303da27e416085730eb606468ae8467143d06062ea817882ff25d423b817903da1a0c2ea869d09721cd439540838d7205e40bf831f0106282c1ed85c482ff25d40f68115058a1d940bc85cf144a1df42318a210f2e0044511417982fe07b451385fb145205e4418417f944e17ec514800100a6288c51585750cd64cac68c8819102e0e14798873482f3231c5118517002228820b5c5770b5d059617f8480810b0ce4297407f87ea17ec0ac8def0d7e0b0c0d187610eb61d8c3fe91d125aa1c848bd8505062a05fc321846d08de08ac116808500fe17b421a924a82a707b425941458e5208444dc408189ce138c0a98c3301022a7c2eb8b9303ea4944418408182a605140b2850d039620a48e881450a1a139c29591691a76051423384e70ba223ec52d86790102368a0b2c153028a139c271816508ce175c5c985d114b619e4928808082cb))))) (q (q (q (ReplayFast.packedGroup 6 0x18da0beca99115e15d4545866f06ad05ee56481a3136904a633f86d30b061fe42f94123847a090484540a1814208fc1208cd68143328411e8ca4813f05543ac823f2121026e973811e80e3280c52e84a1149101b6185811f01a6048a035cb331692106459d4007800e3214139403d823e199c0a44007807a01c404d800710d2078c43740078136001c0358929013e23c2035c007013601b403580a111e614ac23381c51215026e01e8129013605ec434850f10c505ee289851d122d026e04d81290a1613942b48529013600f4036807118be32443bb81090f9e2e7c2308509021a21a2094c09b007a01b403881290a4213942b4852918c21f4428282b910d104a638e803d00da01ac0bd812910d230dc48b417b807a001c036806b10ba30dc4764129807a01b40358129038605f2094c863022613043a440a180da01c40358467038610ba04fc71d180500f601e809b98be1ddc3e7893d00da01c423385110a0d00f6003809f007901be0898a2e807b223c01e806d00de22d418983230ee21e0c8f3889e807b4a3401e807100de026c05081290312062c0c181b50dca08247da8f3f0276411a094c03d0cfe01b4038806f0251028601e867f00da01c403780a102532e0c80940a1a3ae255401e809b00e201bc0c4818b030606dc1218f3f208e1b9409d8fb4813719fc038806b00de2e0c761403d813601ac03880a1025248dc73d812900d601c4606831b1226061c01e8d68814305ec04d80a100de01ac42c92371cea3b248d984ad1b0902860bd93e121ca324c63780a102f6439404d806d00d63a5474b8e890d822544295894282f7026c036806b00de05ec0db81bd02523a0c9f091d70a8105ee04d926b2332198c038806b181a04a49078cf10716009c330854300d601c40378ec30192112422285811152170c10c8eba813709140bd864d00da01c4037809b04b61c0412c928d2025096e94b806d00de30aa04dc17b0c9a01b403885d5128e24bc28b8c5f01361ddc38087cf177a2472122c17b0c9a30140368071048a250c4938c63177909160bd864d180a4a5c122841b04b620a42ff85d5125d096e036807105110916036807100de23cc4948a2f1d260c4a0bdc18b02f5027e291809f02f732ec3268b0102f61e5411b9409015905ee326923700e201bc6228ce518fe1104675409f813e148c0bd806d00e2317c3bb87cf1182382461d417b80da01bc63a81f50022228a04fc4e502f6225a003c09f0506011c27282a304b60c6400382851175001e038806f0522193400381bf0143028412242918a4632ea12dc28305a6011c25c806d00d6044c3a4825b10d20a443dd42d3813e0a0c02384e510c60ae60868c908547011c272817b0546004448e42a380da01bc0fa8c74850b0a1428d809b26c10a16037864d25b2001a141c09f05060a144b342918e4630da142cca718c21ffa141c01112b1027e44f809f127a1434036807101360a0c4928285038a21e423c896d0513318c4024285913e027c49e807108550a0e08984d30e91027e04f807103c7318c8b4409f808e01b4254891709ce240462f87730eea1ddc8e687a70e420b0c0f1810910d21494038806b0a2e114404f809b070a1f4c32b849a84e32c6c023417b9d62477c62f40c1899a08cc060923d1be63cd440c40c18bfe03040bd84cd17d505ee138821102f60c32138c5ff252e4a74542424d8026355a107c32d09bd082e19a82b30c0e31e20f8c03b049a26c44e88451223904f635d813c83df4e4413841d78606339a0e0c6b111d21ac455e844a80832d6482a8dc71e36412c02086d6825b1ac410289ac82471ca478d411189ba237a085c2191a663062052ca4308fe28da04ec2db1275025e9a68360812b309c61486b6809f013c2cc84f90bb60e72049c855038a0e9a032c06510e501fe08f803280cb174c5ee4047a3da011c26581810ba602942ec809d00ca025408682c30ec21d6c3f5807f14a228fc52c8467118901fe02384cb030217642e9807f147a294c4b4860e80ff024c04e8047098e132c0c085d90ba647b4052807f0a4215cc307820b148102565a2897d12fe25e44c0857308ce0fd447f88ef1872182c960898480ff25ec51d8a49148e043416184670ae62e22032c093008e132c0c084c723da25ac4ff4047812647b40858065008e042428f809508c2195c2448f770136025c088888913fa01fc5024095813a011c04980950bb2204403280970a42334c2f040978216011c08491ed012e27f40fb89fe812b011c084810b23da060404a809713fe27f40e284510a56119c2ad87df0f82173c8f98a02812f053c1618a3b0eb6119c3b387bd122a3ef46668529063e255452740958e76024c032809d0a42308423d404780ca0c5c085809d008e00ca032c10b012602748f68065012a025c08683f30b9a1764501818107d2322204bd1ed013a024c0858065012a04b40868efc812b4af49cb862b10b61262032c10b012602748f6810926661e3c21f88070246075c33e812d1f46176c0c080951b4e167c03281c1110a27b40a782c310aa07c43ad85210ece025c16941c1a3da024c0859333013a1e3c21f88070246075c0968fa30212176c0c080951b4e01942cf867d1f2e07140fa88551146148416181ef0c26025e04b818102163e5c98a81c12346222c1d588270b2e0a0c7df83551fa5) (q (ReplayFast.packedGroup 6 0x233c0e088e9090e079a036c5d70c12010400885d50afa252432d84f3092a126435a839e808300442ea800101e201b2005c5d501e20c0c00085d70baa172c008800b005b0c6c63380ba8017175c00880010baa172c00580f101a6485c2d590568017172c2ea800114b6175c07880110b0a08e42be8949043615ec18180310392002c0208099005a33146df885f050e0364209402d8bae172c2be821b129215ec2ea80f10606072411c80110002002c020809900590106018863b1886178c0698040813318541a5402d8baa172c00080f112920c0c52180110016486c2eb81c9149a193c32e86550cb6296c30486650c7a097c07086b70a4e126425c802d037216fc36493ad17d900b644680988017175c0e485cb0baa00042be80f1129215ec18188b10c9e197432a86650636002c0468b23011e0dfc0c5818f005a041c3eb86cf17ca02620e4c6090022175c2be81f1039218ec2ea80f10502075a0e4c267039218f20f8c631132906862ea830b01e3182418b82b301e2006c0d0863d03de182415981a10c7a03c448341ef965a081c00b926103dd06862eb80f100360acc18b80110c1206842be886d03e202dc11b8b2c83e3175c15983170022182422f851501c6495a0e4c86d046d0686078801b0b3233e42f0414984ee0a42078c1490baa03c20cdc29d096505ae619806882930894077410b82d62aaa077c5d502161a1c034869f0cca0524077859505be48547504157877e06020a4c5d70d0e172c42980ef0b3206043438da10b1a0b54368411b95861a1c06584fb0df20d9a085c01100d213ba077c0690bae00442ea85cb000202ee94b8181146e4eb42d5815681070e4c36c40698bae042c2ea80bb00d2181400885cb105e020c0f4863d0c1603bc2798da081df1ae4029851101dd020e2ea85cb034200440008a5b00020e1404189f3149a145c8b3879b1731042e05d8069002218c41b387430a861b3a077c693115e01ac52d40bb80d2423434286870cfe18142eb882f0606003c04ccbf90b564452035cb490aee01aa034c069072a0e5c302847900221a7c33285cb0baa164c0d08001013202ec328865f09060b4c29b881d1b2a087446181c901dd03a6068907d01da0f3404140bb8baa01a42c9809907260e5c008869f0cca03a435a848d02161a1c33080bb0c81042e1838b51085103a603480110baa0e5414a809980d20e542e585d50342000490b860508f20e5c04c849101d101a6034862f002201a431080bb02160cd41f583310baa046c1838d508237042c19885cb00d2188400886050baa066c3a9869f023619942eb84791376233c55d814904ca07b474092cd03e10526085860500d2004405d833508f222044c4410b80d20044169862102361b4c2a181bb0b96042c13e85d50b2a18c41ae86b50292493c24e41498c0a11e408d869f0cca35340a4427d8c0a167432e85d50c620bf41ac411b80d2172c32786690cfe175c4a48d1b03da4b345148011249e3682034c0110c0a09f44a4866518aa01a42ea8313062a194423c82df02360c3218ac2df18aa0b4c34f86d10d9e0c5419a9371235213ec1a9848906590c5634f927686270c4c13ec64f0d9e0e04368833518aa01a400882d30c0a11e48d484fb0e3e0d5413e8ce68627315400a85d50c0a004416985d71a9a0c5419a9371065a18f443a831306890cb61aa8bba862b00443028d4d0baa1b44189c651061b493c24c42d3818a03241998623204d05c633784b6800f001c0b84057800e015a09ac00702690b46003937e8573001c3c542a3800e48ca148c00724690a2613188f6850b00442ee424f849e3542141c53d1141096e12d8a6e81fb1ae402984cb0d72014c1e085cf01fa48e41688c4f0b0a080414183ad214d0a0e07e85850d72080491c80530782173c1688c4f0d360eb484d425b83962a4a12cd1d70c62011c34d835e838b07140e18afc84831a6c42f40fd84821ae412c827101fa09cc12d805284e72994180425b8b0a173c331869f07460f0433f8c4f07fe1a6c1df80f9006509662e786b900a628ec36e8a3e848b358495c82368483090413880fc84831ae40298585047e0c041e08241048718bc872424190ea1b7c03b80731d3a0e0a094c45f273e37b207ed193025218bc8eb90e5037a03f2094c6b900a6161412180b3025209040de90e5067e09148c985cf0cfe0f0434f86631866313c42f844f176620fc1d9899484831ae402985cf078219fc121869f0cc6255417d81bb048a30cc12041298b9e0ce409442438b0a090c122c6b900a60f042c283990b9e313c42f42438d72014c2e783c10cfe1a7c3318c3307fe313c1e0824190be03e45dd423f8d36011a11ec0471a110396072836c83c7135c96e418989ae0c520bec4e5008d05e6023914880a729140bc817d00a6176c521417d8bae05f208aca5b138e2d547f68679022a1b9c3d8874c82fb1754599417982fa1a340bc417d82fa175c0c481a3830e030a0c4c2331479061e112820082fb05f40298001002207b45958517106217ec598417d82fa061c337801108b22dfc2fd933f167e2cbc2718b7a830f05f49a581ed00022dcc28b8b7f0bf64cfc33685d116f905f60c388030bfe1da40f684b302fa30cc94b88ae830f200c337869110321d7416081ed0966003c2ff817d0d0e2b0c532895b1ade18da0c1c0b5016e) (ReplayFast.packedGroup 6 0x36603186630cca060c04d8663012a030c185409b8d5a1abc333884b07c9025604d815480c7018c333811f05e22ec2031c0630cce047c35686af0cc61aac06c8c1b012a050418382e1182d036633286630cce0512031c667023e198c03180d909de06bc64b81471869018e323864b0cc62eec031830a81b31ab4333811f0c7615bc1f1856b0cca198c0dd939502aa009c00a88350616038422482b101861ca406c40e18cce047c33286490c8e198c2e480cf0186038204dcbcb190e1ab435786670d56041c0a381b3012a03d404d4155990e1ab435786ab1796041c0a38833012904be63e8663060e1ab43578667028e055460f81b3025e026a0c1c0cf06c505ce0aa81471066307a060c6650cc61704060813e82ab199433381470282305c0ef8c3e820f041c624412d8d920304559410799da2f2a070ca5b06c61ca479540d986c6307a05dc69b0bcd02de34d9098813f011c34d86b30fd902661918310811f381c023400f811e003c8b98819252e3cd2007c099001e002c0774099a2e6206403e808f252e02645838023011e020c5178a0d099a0f7a04ccfd113a901f6007807d0016026203ed17310421f8440c87c9011e4a5c266807d06723f8429480d90aae40cc3f184070bf62d8c1168b7e80fb026418d89730046023c3038ac30106027c0fe80b700fa13ec18f829f017503661be87e2817713347d38a10813f026418d89731586020c34f9253013e033c2978baf09f2052c03e8475040a2264415409f8c0e0c6c99c84fa8133023c94b9173103203bc3f4408f8336003c8b98819011e2b0c53280831ade0044291869f063607f41d18973019e032c563808d0fa9023e047801115460a4a047c011151a1f8c59f87051515020e04f867f0d0e003c50380830d3e191c1d1867f0d0e003c3428a5b013202147f6808f22ba1d6c7ee8982813f19fc343800f01320d8c33f8687001e4c4c194808e81330044041408f8cfe023c51b40838106023e343800f8046003a042c5730aee2e8a041c0830cfe1a142eb80ba810719fc0418b650cfe118c5c98b810a562e048c28ba2810719fc51b80830cfe1a1400fca5b0ae6007a041c67f035d01ae0aa809f1b6a3b2a011c2a700460cd428a84da8047136c03580850346020c04c80d903f60ccc01180cb011a01d4358808f15d503666bd9062813b46f434a4099899a19a44728d92811f0ccc0fd925323fa213a03ec6d308921b42035c083004601ac05b87d723ed01d618c876f00f9008e18c80750046004c039812d032d01ae15880830d1a01aa042c08306323fa426d8085011e232429e82b118d20d72047c0830346136c04281731fd2158c0c1808f0da607ec0e6408f8106136c04288d9011e148c34f86470512030a042c5231fd20cd448781d08107020c042823315ba1342042c1870965020e5f782270eda186c31386850966136c92983170c0e0acc8fb826d041501ae18c8c9c8083002c034401ba45e38ea005c00b03da4d2c00d85d5001607b42eb804102d6004494b806b01062d245b68b8b058231941c38f448107004494b926880d749a45ce40418016004407885d5008200442ea921b01e2002c0f68831010601ac2fd8b9c810717ec58c406b8022175490d800b03da20c403581c71af901ae2ea800b03da0b043b187e100361a1c008921b0b96296c2eb875f063e1b447f0860b0a521564261806a8083486c0f680d3008249a4572401b802203c42ea801b001607b42e5808307de0a7452d921b05821d843b2875d0ffa1a8c3c18099010a23745ce40998bf62eaa042c8dd13b634fc58c40838036002c00885d50b3207b46cc85410342020c8899121081a20c2041d34b0b8101b60ae863c8083210450c402d9d0a021431e400b8bae17542e58011000200b42ea8001002229342e585d50002296c005804100da19e47f085291d0a182c07885d70022486c0418af313622d240e385770bf623e446f91810fe2127c2d6408388a20104005806d1d0a18bc34385d70b96214c2ea800114b600441d684c309e64552036c5d70baa0004078801100da277c5d08b1d169a130c54187dd11f22eaa036c0110baa00042eb85cb14b601b459d89d1173a23e43f88b5c80db004407885d50002175c90d809901b201b404e81c701060d3206cc0f10baa00042eb86c50baa172c0008a5b098614c43e391db0fbe1f049c38b8a813300044d889a508a2130c1918324808303c42ea80010bae004490d831f008201b404c89df13a21144068c4c30649026600880f10baa175c000921b063e0104036809d013213d406887ad1085034600885d5063e172c52d8d1f0d8e18342d3409d961a2c7440784510649026600880f10baa175c000831f008201b41a68783010623e45ce40838f0e1f84261855c80db2bcc59d89b1169a071c399404180820c7c07885d50002175c005801124361a1c0368099010627645798b3b1692071c453408380da164c00586870d3e175c2e586090082020c1dd80110cca026404e8491176e07a416a893a813b172c2ea800114b627641d686b500da175c304804101060eec005809d01b201d406840d9872e12bc6d440d180e6034204ec5cb0baa000452d89d9075a01b42c9800b06721a1c2eb86090082020c1dd80110046009c15d84af02c607a406c809d03d5036612b80d081330e5c34f86090cca))) (q (ReplayFast.packedGroup 6 0x28b451e84d7071a0e647b0408f803e023c4bc81c3141d023e02084e5023e10cc34d8f1a808325e400f81c5008229140bb804280830104036c5d501fa28f202ac5d50321010e00f8a0e8083007c0208b05003e267c0218b02808301044df8b7916ee010e17a91728083010c0f6934b243601044188b810bf22e2a021c4b3148501064e385cb14b6010c5228b8b0aee010408a4043838e0b3a010ca99263a2dfa00fc01f148612cc0f680232706291200fc01f0086023a00fc04300420bfc02387fb0b9e02444bc8541148a043400f81811ea6123c2488799222638641e3911a8087011c2728035957e43e45164021806a008410884d515a500d601a80218042290a01ac023148a12cc0f680f110ae00446cc8ad114ce13142a34021806a011c0108181097217540214035808e00d42728a2c8087044c2318eb121f21d8c32287b908d500de2ea8a3c806b00d451d8a4501fa00dc2ea8ad2806f291407e814f0baa270201aca3b006a04344bc403580420604298804709720b0c3b187e123b5008602384e709d24a5c87c817a803f14c451d400f879e0602003c647000e003c00f862f0da1007e325800f006e001c22c801f006a191c32c81bb05fa0272007c01f006e001c22c843b037a150a003c01f00421aac31e80070d9a06f40b04007801e008433186af06ba342c629830b00aa343c6778d03190e108c003400f803e0084355863d006e17440f283ef003e0084355863d0892182c33286af0cc6199c0078c5109f24f841348a5514be0d8c0ba40358cce00dc01a8459252e116c00f843b0042199432386af0cc61aac036809b001e343410f874714b6005c0ec826911ee010c5488aa509760e3c085409d806e116400f843b00421abc3318667042e0d7404e80cf11c2348a04ec6650cc604b2036c037006a116422d801f0042191c35786ab00da17446a180a104d21c9c04e81bd0da2026a04ec11b0cb1026e01b803508b2150400f406d8c5e00d60368037003e14a401086650d5e199c355863d0ba21544305939d0aa6350c13480170056073c04d8bbf196a32946578d25194232a4212827505c230fc1d08035195a0d9402b409b8cca198c3338363001e026a036c03707c201b204dcc770b0d01b601b83dd07c61744331866706f201b40d780370d5a4ca2036cd2f1a8e100c6a04037813600dc0c0806d07a6035a04dc037030201b404d80210d5618f4081879080db00dc0c086650cc6199c5f48bd3099a32aa01bc03717c6007c333866300da2f5c0c08be917a60f0c0608bde806f007c01b809d00da258c697406d803e00843558ef50ac601b204ec037013a0084355806c813b199c3328663030232ac007801f27b602e201bc181003e14a433286630cce0e6401b80d707a20f1c6558d350ac64a5c04e80b081af06043328667073200dc00f8663024203062b184ea806f05441e983cd1a55007e06c8037003e026c05cc6650cce0e6439a8d2e806f007c331866711c2007c22c86630cce06bc6a781271a7210c40608d230362008467e82790172035c1e0801f025600dc09a40c18c8e049c00f845901c218bc36780cf1a9e34e406084ad18b5030616e80c082570f9c697412787c2007a070c01f0136007c331866711c2344a06cc01f0cc6199c47040b9803e198c333809b11c22f8a04dc6630cce06bc22c8ca2803f008404d889d00aa007c06c86ad0cca191c33180e119fa344c2b38d471a9e316c97484271a461b4c0d882790b8202e409f40e18d5a198c333856b09dd026e010809b0782007c06c86630cce2f1c5ef8be7176a2f8c070842707c62f5c02d84ef246e2f2c2a68bb925d2114c0d58bcf0f5609e415c409b81b20084355863d0cc6199c0ae809b0302198c33384f1049504866958d2d07962f4a083c4471785007e06c81270cc6199c08381210256007c51b412b80421aac31e860b024e041c0908667001e341c347881f0fea04ac5198a390ae6168c25685ac8257199c0078127020e341c09581218cca198c3338a550a7628c2083c0210d5618f430586650cc6199c30d85d10b7206040838a551462295c940871b148e23244be41078cc6199c0838a3714be17d494b851d1192260a083c6470c96199c46a82fd063e486451c825314c10386010889d01be2f1a06cc6ad0972159c067c6630cce06ba05cc8030545028601086650d5e1aac0ec80b8808700840508c0117ee08ec5fe4035806a2f4c0218bbe81732124100409589f2468a031c38f146d008604a8063004219943318667019e08045df836314f6026e2788be2812b18ec010809b0e9619943318667019e080404a839916ea0d8c0618544813700840c086650cce18ec04d839911e9026e31d80210302199433383cb0df9018e33282390402018a01ac037006a32b2031c23900c618ec04d80210cca198c31885dd0c92191c5d68bbf06c602e42e4828b09b64dd205ccbdf00421d2c3968bdb08062f4a04dc021030219943338095181e0f44604409580421994333809501361cb439a8d2c813700840c086650cce1cc204ac0210302198c33383cb07a20f5404a84f11a71025601086630cce3092031c63b00c608e435686650cc6199c2b79297035e32dc123892106c5018e46b802180c602e401080130cce0664099812118362ec40a08c1680c7018c04d809501b22efc63e812f02e5) (q (ReplayFast.packedGroup 6 0x13941ed4025816a001e0bc804314ca19fc34f80070efe04cc00e80150052164c1d04007809e255429491d72326010c1c28025000e000433f869f006601341ba810305fa197415d803d046a148c2b7844d154218cc03d83b913e1013e2ed804f21ca0cdc0218a650baa03ec49a8500809f1b34317856c8087176c0c080252326011c33f830114ca2b0c2e78d6f189e036431d845d01960c1403b807303fe0d3c4a083cd07a6048c76e40258b8a001e34f8007004a011c8c9804f00ca01cc090804280cb01fc87291d7037a001c01285d5175e04cc27c804f0ac219fc34f80e5175e13e405c804b1b5a11d404a80648173081406e80b9011503961f38c0a80ff18bc0274065998e01fa027c04f000e039427c8065020e4392072c5cd0bb2313a027c007004a013c06cc3bf07da0602012c025016b158c121409586360f92012c4e9004a313c2e6800709d2009462786250129009627284e9030217541cc8240800f02d415a80b50cfe001c02391930c7609cc2ea85cf0bb635bc297893510a6055a003c0b50cfe13a427280250a46157c2b286d31ade1ac435a89ad051e19fc34f88b301b20394003826e81cb06045d98240804b009405e80c70a7a03942b5402589d2060427280e7002600948d1839b0482158c31990e481cf0a3c065887b1bf502d608a810f0cfe099c05a80e70ad21394778812a81cf14fc14140b588ba02d408a80e6816b139405a8115025a099a08ac1192326011c08a86b10d6a09a4299812104e604bc093853d0ad904be08a86b10d6a148413480b5025b19fc095c69f000d049e065859b25e5048633f80e30ac21b4c872843d11660c0208cc1150a42148c2b285cf09d2060433f885304822ecc8db80b302661a6c0ea4115822a13a40c084e50cfe17541cc85cf10a609042b18cd0822b14cc2b4853d0a7e15bc07180cb008e19fc171410f8d623702073c1790cfe29942b6853d04ce039c45040fb81f615ba03ec4710afe01f2085c389055d001e0038244820b001c53640f9800e03e2081c007053103f600391c881d7001c48f40e1800e10e206ec0070295036600382be81af001c1ff40d1800e0412067c007162d0336003870e8183001c2dd401d800e007205cc0070745028600382ea813b001c3a0409b800e037204cc0071121023e00388828113001c53e407d800e0b9a036c007044500e6003803880af001c7c94055800e4692029c0070c71010e00382628083001c29c4035800e0dda011c0070d6d008617e800d906604cc239849a801337f4000c009141e00340368000801b00d451d8001008e2914011818108a2145c068831f006a13b4010800d02fe1f4c2fb82a8806b000402384e5145a008c00080470972060428d838725b9008600085d5147a0004011802105ee0bfc0c085ff071216440f6923903261784127834880430024507401f8776076c1bd4009801200d40e5801f004207d49d84035801228ec00f81f5000200d45168189055d00d6000801f058a40f200fc01f001a00d401086b900021504020804300aa13b4292853100a5015600084e700a9014e39f8cba8087007c51d4041803e28ec00f800100aa003401a80010a4a0c6c48985db0e7600de26e8180806b007c01083471526096c167401f93d2008c0c08001001a0c6c29189130bce1a6c00f40238bb60002010c00100da291200fc4cb0e75002601b8001801a290c0008a4500a601f40b58c330012007c336802112622b4c54a91731586206440f881710361d743fa87bd0b8e2dfc3d28577179a2994266820d0a7a14a406583ad156e24ac1d88469019a16c40b8861110ee0b040f980568043007c0008053148619b434888190fce22f200fc00d00022914521807d1866007c08c8803152d007e0068001148a290c03e8c3302d6008c57f8a9516fa45cc113881910460c7c3ae87710f122e9a004c009003e00340008a45148601f4619811924ba215a00fc00d00022914521807d1866014c0b580090b8e03aa004c00d00022914521807d004619c40b58aff064234146f8813b189900065218001263a1ae40068dbd000200241148a4300463aa457f40018042003400f831b148645cc40c87710eba008c16081ed00022bfc01a852301310086006801f06360024521917310321f9c16383850bf215d43b8875d102e19ac00687e31e62142c04c8040803f008c5378a4322e6205c8ba91830a62290c549801100422a52004ca4322e6208c3c4881722ea20643b88023001a05b4021801f14de22fc6b193632686460c0d2827b01b610d49be82d11072496c004815f16ad007e5219173001a1ae46de931d10321d740118aff003e0b02021ca4322e6208c3c488190ee21d74006804326c60a7c9be8221193e1f2a021c023160501060118a43021e2832011ca43004608c45224021a2e620643f385852472484c010403594862dfc9958819179a3f4200fc8230f1220643b88e4d26c609449be400d808200340c0801f008600d425981ed011227048bc91728087084400fc00d0302176c0068053003e2c1469b89c6801b00345218979021a19bc27081531f1d00364bc808f0082026c290800d173e11cc184800d011e00ca006c00d0136023c0208521049a010c5228a65158607e42b440439a6e010a006c08f0086007c1809193148a00344fe409b8baa047c086808f0782) (ReplayFast.packedGroup 6 0x2c2ed802d186617541cc806100ba016462784ed01b101660168c3300161a7c65d831b0bb6175402e862f0c7604a407191d7021e013c5d78cff1055010e00585d5005a018402e869f00b2010c5178c0510aa0bb43b087eb148e335452440438016010c2ed90eb0301016600585db03020164267800108ca021a02cc05d001617542ed800108ee060405884bd0559002e0318059005a30cc055800b0012018437081148087010c03f8061022a00b4040800b186600243708a0c8103018c021807f00c2045406180ef001215cc30087d880ff00b40b380628087010c03f816500c501fe016804318661a7c2ed818100fe0e245068cbb0a1601848dd87b70fd6203450a407f805a010c6198a0d0002175402e88151611010e03180910baa284c03185d5012222b402189d300fd010e2ea8061115a2c3c539860102161642016c063005a01840778081008602442ee404380861a7c04280fd005a0c72042c02d01de01745518d99010a294c3ce8830810b0174343802d01de02043678e8518aa36645518529063e02140c089a10e8a2c244d08110810b017401680ef1d0a31546cc8aa3063e3f1442a88ad129e0e9a040c5db005a01660778009020e018408a808d00fd010e01680ef0a16010c2ed8095012e0022021c6b1005a1a1c0218e850d9e0ce402e8543235202f408d4043805a1a1c021806101de1774429818100ba18bc276848d0481010e343806110a600b4077805d00b218bc0c0820100860fe202cc6b1005a2b0c343805d18aa1b3c43a91a9248d010e04984a2805b00b43438062805b018c02e800b0152002405a80e71f8a07b403081151586010c1c2802d0c5e18ec0f486d10a6626aa021c0e70bf21daa016c05d000202d400580a9001217e403082250bba00b406c84b90102040c0218c15063e0162016c0a900c2045400580b50c0e177407280cb0002021456783b5005a182c3e640a9816a176c0c0805d00c2002c1128853015213745ad80a7075a137452885f912fe285428c8b8c815329245ad80a8816b0894030805d012a176c0c08853189602d45cb80a9899602a205ac09509ba2964054c3ad014f415c34d907280ef25f40fb8a4680e701cc03b8e9d04cd02962ed844e812f041c7e2406380ba018c04b833b00c219fc2ed8c4f0302175434f80a523260aac5dd81051bb204a412040a58602025e03080630cfe176c6278db900ba029412c83350a861b3c31780470d3606042ea8096814b011c34d867f00c2176c62781810baa30c421d809790be020e4498bba80d3047c1788f4880c7018c00585d70302017403480ab070e4a5c0f14063801217fc041810700c6001402e80b50172352c190830f01a5020e00485ff00c2045403fd00d0581018e02e869f252e301407340618ba2000448c85cb0a52173c004809500c20b1c3f291d1014d0186004805f8712060202ec001000e025402e808300be1b3c294801100120b94055405f800e000404a805d0c16004400480f3015501760008007012a1444008800912d6180c0c0405b88a2060202cca2f141a253c04b404f8c0e30f2002c005009e03c402e80ab02260292002c07f000a016c000400580fe0164000831705660d1c303823917aa37dc00285b5064e0cbc12485e710121cfc97482db23662fd437f806280b30c5c303806117aa37dc04a804f09b202a4000831705660d1c30382391596017c62884010e1a06fc13b805907ee4b3c3bc829080c300040278317056603c430384d900c218f414d89390bba186c2db861d017e008c97180a918a2202205fc181060e24ec246885e80c3013c26c80611596489422f4061809e03c443a89190bb9016e06d81f701c9013e04a916b009e47dc22a845b060e3c3c1078514809f174418b82b301e20d1c30382390c16046428a829b00c226a405f93a70c521084223830705920b7492b83f103de01fc02d8023031e062c09e820301be013c13a8291074a10140d3404f801235540278c9882333c3c22a845b164e1452004c00914a9010e0048042810b002404240d38012034a052c009014902060048080822b002452d410780120d8a02ec00900b9040e0048fec81f7002439440e78012486a072c00913050376004898e81b7002452640cf8012298a065c0091161030e0048a768173002450c40b58012281a055c009146d025e00489bc812b002452f408d801203bc1eb4009854e00245299173103617ec993800080ff016c6024009a2e6206c0044075870e060202dc05b0d4a0c64159826926f208e41a384010bce1c3402c82770ef20d7496792df02b60a4202dc5e7068e01d409b80ad00b61a9c18c825d0456065a02dc3ef0eaa016c11c840104f249e496883fd084202ac14840758d4e1a9411c8319068e01d41aa927d07521de404682550802177c93792df259e09ac39f918d052210b40df405581e20152032c4e9008d01560328933047e0152032c523063224cc02a808d1fd208e41a383070566074404b83a9041e108406780638e12067c200870d0bbe036c0a440558a4637e42f3826100a9013e0f680c300c62952021c2270da61b4452d85290c161e7a012d113221a13f480b4007800e13a40c080250086090400384e5009e13a44398ebf0a7e14f45f0869b1775013e00384e909ca0f6c00390e5004a13a40c0869b02ba217a021c00709d2)))) (q (q (ReplayFast.packedGroup 6 0x173c2ea844d006600340f0803d000a047c0048068807b025401980470972003494b803d064a28bc42a836912f500f60058033130a025402384b9001a161c1b48a38807700940004033808a00cc04a85d5001a0e648b582010e6a4262019c0950baa003402283990b9e002c18c916b0b0e0d6c1b08c41051a0adc2f38001007600cc29688550a46014c464403b85f61c7c1a5403387321cd48894031812a00341ed40299afe02d47a5401b812a0dcc07180d4801b0254023869b001a01f400d885b012a006c023800d091a0c5c2f38bc504c20d8200dc01b012a003418b85d50c0e0acc031804e80370254023801b089a01f40be84b900161754100863b06be0c7c104806b15c200f200dc0950b9e00340ed804709ce124403e85d50075003604a80010b9e011c34d807d09ce05f40058541001a0d2c3a583bd0776031c014816301cd003604a8031008e1a6c00d863b0b4235440068bba80630254023869b0b9e3574005863b06be29ac14b80308037002c04a804709ce173c03e843f07761e3c34d834b00364ccc10d8031812a011c34d80310b9e01f40be84b90baa18ec317916b04020d7c18f8f9f00e229d404985a9014d006e04a80470d36139c2e7807d087e0eec1a5848f02fa175431a863b22d608042d0800d008642c400080c300ee3e7c00d92fc804b00cc012407d812a149418c804700fa02ec5e2407d813e0252036d21703c243f4055910280ab366c2528e108097012c02a8e1f015244ca02ac09701723892025d12f1c3a02c4896403d93ea0c944f5403587b60252019c8cd0172036a001c0950bb602542ea8002802742a485680b11bc9000e04a803500061a7432884990d064ccc1504003806a14943f98003007a468c06380328007025429280350fe6004c2908881097e12243c785cf0776012c06c82130c7618bc419800300fa00fa01ec035093214840748033820200ca01ac493007a00d407f80328093173c04a4035812a124c24386a7007a1a5c01a863f0a4a236c29080010016150401992370266084c024404b8a421a9c358806d011212ac20f403d812a236c34e8683272e0a82009c013012a00f4244805500961ad435889ad007a149400b4055807a149474e8017012a1224025c5cf07d1004e24380130a4a124c02a8032807b125424c8edf002600f402c85e30d6a1ac431d832a807b025402284991dbe00f434080d9087e0eea01ec045092a1a9c06c803d0182033201ec499092a004c76f86a70cba00f2022c5db0129004e04a85db012a0a9400c8013093201142e783ba802702542e782a50026012a026d15722be02c4724404ba42e149404c849300650116026804b008a036431d810e8133005c00380590132005415281330d621ad4109806301b1026604c91b1092d026602a80d90426040202ac0950d4e0e7446d93970d06015416c869c80b3175404a4017812a175404a85cf002d01260248059011a028c4bd4017800e026400b865b0cae194401e8033003a03a4227849c81d3121c10980d88133025432880070002002c2a0823d06d611cc32d865702d2144404c8033003a02cc10980d9176603a404680a31396033c4e640a38a56252c174908281330254023848b0096011406c8d5b10da084c1a088331c61000e04a80470005022e0ac877b0e25001e07686a901160254290800709ca173c2ea847b089e236c328865f06d6026411e80490612356c0728e308117025429084e5093a022c66380d90f1e028c669804b0ca2173c11e863b1ab6099c3ca8e3081db02542ea809509ca14845ea865708f5006e04385350035033e2ff80ec812b033c0788001035a0252078c5350001033e00580ce81df385c88880b9223103b602f876a81d703148f740e58e5e014201dc201010648dc01d83a701c9039e00880250156233206fc01101bb233405a80dba236406427e9114818714d453f40b7816e383c05a910a816f030c0558e10815f00247a4407fa1fa02e487f407d806e2152032c0911c210166076907d012205ba02ac0350fe5004606d911c801335fc05c8f4a800b0024002805500fe0024002801101f6011c0578201137203ec1cc805f016d015603280fa8013148c18c8109032a00240db920f001204242918319032a074c02a81b70016005409892c88013148c0848319032a01540e9856b11ee067400a800900a6492405640098a4615ac08481d300aa0bbc0ce83190dda0102002c1090a4205f4002800903a60c640ca80590ad62a846888657005e014c0da81d080b305f4084800903a625ac2908319032a0374008838b0936258c02480df000a041c1008307050a185c208870b0d12016415b807d03a1039684d8ddb016a427206fc5210632065491b8bba81bb14842b7856904fe00ca02cc61d0c3e0424005852100120c640ca80590ad606dc2a540599fd2002c319845d03a2083c02c4009821a05f400280dd00220024983809481b7449427e901c81a70fec404405980b24b8c0e840cb8876150a061c3c3030102fe1e4818081730f1c0c040b587960602058c3cd030102ae1e8818081530f4c0c040a589ae060204bc3c5030102461ea8180811b132c0c04087875a0602042c5990e3102060dd801c80ff09c40024063802e0852030c5d50149016602a811c8087002c2a4402d816603aa005c02d0086002c2ea8aa2805b) (q (ReplayFast.packedGroup 5 0x646c181328033014c0088d5d002a251491b8001004a02cc0d44015800a179c00a80eb00fa024a00ac001012a42c2008c00500a613b403585e7002a0044013802b05760eec0c6834b0906034200ac5e7000a00f42c2806b018a03241de80d700a61614041834a8023179c0088005002a024c0538047077a02da00ac00504320054021923702664e540638001077a0d2c03c80de802b179c008800500d6005400c818d077619741a58047246e04cc040800101ba031c753404780a600f42c28082807b01640338541007a0254000403da0be072c5234005800a002c9998a6b013e38347a3814720a50016024800500a6011c0349297007a43e4031403d800a011c02a805d00a601a494b84b9039615643ee87b3007a34c44fd403d80a612e40e585590fb645d43a7803c80ab0014023805500bb014c034806f145e4a5c25c8f7e80ab00f42968000808f017c0058047013e017402a405f80b2002c02983990922011c04f870680bb01b4706405580fe3832002c05500ba001202ac05d008d014e022805500be014c11782a080bf019402481e100b2115c22e805f024a15a2032c04900220114032405f812e03ba029c06b00a5015602f808500b20124029806500d600440f080970426236c32c81390002015405880310a6a446a02fc049008a017c31780650021017e022806500220784077863500a601ac0428a7910da00d41098df500061bdc02f82cb1405019604880a903b6019488c40918156003c0488e0e815744440558e16815302fc05a8e16812f025c70880a92215025e04b80b11c1d013602680b91c7602fc72540b9812202d48ac40958a5614d4527406180c20252002c00511a1029e00282cc81470b1404a409f800a21fa04cc7a10129024e20b8094811300143d74087800a22b2042d193012901f600291f080ef001418e407189d20252035c683012901a6273809480cf00145094063800a283202fc0050685016e34d809480a71a7404a404f89ca0252023c0050679010e04a8005057a009c341821905f24e3c9b3403d801600c2008d05b008a38540a68147110e448c7a7806701ea0d2c9ca874b246e00440004033812a12e434d80a7138602e482a4031812a176c02c8a57000a286c2ff8031147202340198a4f0396145c02d8cfa80670254272873b00be22dc2e78a5d003e021c8a28085214e4bf46028006806317fc2fe401f8006007a014c0050601004e04a80130d36427a006c1dd012900265898005812a011c34d8095001a011c00480051c0d002604a800d0066047c0248047008a00246bf8f4f0052076c6ae8f4901563d3a004c0950c760d7c18f803122d6) (ReplayFast.packedGroup 4 0x1640248c051a66021c0094019800a000c24a8497054a00cc9048f3b05ae0102007c001005200c4008806b0a4a0064002849501b2003c32f801f013a16f406380a7004100660148011012a1504035800500321cfc00f85b3156a0dc42de80bd018e029c01a801d1c62242404740318a820014001801900921e62011c0050061006e00d8022806b48dc907809b057a1c92018c035089a00dc000854d0a8200c4286852d0aae392c84187dd028e406a01ac001009215342a0801f003100ce07b818502d100ae2a080951c4e44fc058913480531484027856e804f01d405292dc804b1834022805914a61b840678a350a2e028c525400580b6001200cc67b012a013200ac07b0111003e39d8737001e1c52008c029000b002c0028053002201c404c85e7002a006401280af0696047c75f85630c6a115c02b818518a200ea00cc01100a601c402c8005013200541cc8026802b004402980710092179c1de83bb0e2200540508018804f014c008800500e2016404c80330e6a051c7074025802200140298071013200d200ac01100a601c402485e7002a0ef200cc00500d6031c0538018802301240084019803a0bca00ac0050192029c0494011808a0044109803d002a014c2c288931776236c099401580a600446ae8015246e25140008025086e))) (q (ReplayFast.packedGroup 3 0x1c16187630e42022c4bd401587f6000c18d801500a2032c069801a802b000c016821301ca02b2008c0050006005c24a800f092e0fec008806b0c762a8447e86ed003a045c00c843b0a9606f49ca80c5007200540a1401d80d603e200bc01100d6003c32b865f01c20014001801d00b218ec020807700e6005a00ec01100d6003c32b865f01c211cc0028c0500324e5465c800500b2080402480c5037a38c410c8061009600fc04383230b0d006602c820100060004011856910aa023404a90ac8027001400180010022003c011806b246e006432b865f08e60e2c01780e102d215a406281b5149e00ac7188323012a) (q (ReplayFast.packedGroup 1 0x9433986b90bfe00042888009242100163708003001628e2001c00b008a00040078023000a000c0098017092a125c15283d90212004400a824d2362) (ReplayFast.packedGroup 0 0x1140248001000a000c51940058a36009a000cd590006003400186e1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37461 : (runProg 6 (evenMask 217) (s37461,get4 s37461 0) p37461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h29 h30 h38 h43 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7300 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5096 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6058,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),(R Z6826 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4121 u20 20) u84 84),(R Z7479 u80 80),(R u38 Z263 38)⟩,⟨(R u7 Z1145 7),Z5252,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u58 58),(R Z6300 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4483 u109 109),(R Z7735 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5627 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2316 u61 61),Z6532,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,Z7055,Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5826 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6739 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7184,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7359 u28 28),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5131 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R u120 Z2859 120),(R Z6850 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4166 u20 20) u84 84),(R Z7530 u28 28),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),Z5297,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2194 43),Z6354,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 Z3191 62),(R Z6939 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4576 u117 117),(R Z7756 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u29 Z1554 29),Z5666,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2386 126),Z6584,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z7075 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),Z4985,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),Z5852,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2625,(R Z6757 u68 68),Z2625,Z2625⟩,⟨Z3663,Z7209,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7420 u80 80),(R u1 Z44 1)⟩,⟨Z1088,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6180,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6870 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4223 u109 109),(R Z7594 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5449,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6410 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3231,Z6975,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z551 12),(R Z4646 u109 109),Z7793,(R u12 Z551 12)⟩,⟨(R Z1603 u93 93),(R Z5694 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6658,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3506,Z7113,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z759 12),(R Z5030 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1818,(R Z5976 u68 68),Z1818,Z1818⟩,⟨Z2655,(R (R Z6779 u68 68) u80 80),Z2655,Z2655⟩,⟨Z3719,(R Z7248 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6893,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,Z7673,(R u71 Z363 71)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u12 Z2262 12),Z6468,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3322,Z7012,Z3322,Z3322⟩⟩,⟨⟨Z626,Z4706,Z626,Z626⟩,⟨(R (R Z1658 u80 80) u128 128),Z5773,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2482,(R Z6719 u68 68),Z2482,Z2482⟩,⟨Z3568,Z7148,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5058 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1850 116),(R Z6012 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2723,(R Z6801 u68 68),Z2723,Z2723⟩,⟨Z3762,Z7273,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7308,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5101 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1928 38),Z6070,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2816 126),(R Z6834 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4129 u20 20) u84 84),(R Z7502 u28 28),(R u38 Z267 38)⟩,⟨(R u71 Z1158 71),Z5257,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,(R (R Z6312 u28 28) u80 80),Z2169,Z2169⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4498 u117 117),(R Z7740 u28 28),Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5632,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2321 u61 61),(R Z6544 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,Z7059,Z3385,Z3385⟩⟩,⟨⟨Z686,Z4927,Z686,Z686⟩,⟨(R u38 Z1724 38),(R Z5831 u109 109),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6743 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3619,(R Z7191 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7379,(R u65 Z32 65)⟩,⟨(R u29 Z1032 29),(R (R Z5136 u20 20) u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1987 7),(R Z6132 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u117 117),(R Z6856 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4171 u20 20) u84 84),Z7549,(R u7 Z315 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5306,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u43 Z2204 43),(R Z6362 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3199 126),Z6946,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R Z4623 u109 109),(R Z7763 u28 28),(R u43 (R u12 Z497 12) 43)⟩,⟨(R u29 Z1568 29),Z5671,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2401,Z6600,Z2401,Z2401⟩,⟨Z3471,(R Z7079 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4994 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z5868,Z1768,Z1768⟩,⟨Z2632,(R Z6761 u68 68),Z2632,Z2632⟩,⟨Z3677,Z7220,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R Z7430 u80 80),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z6194 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z6875 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4228,Z7627,(R u71 Z332 71)⟩,⟨Z1341,(R Z5465 u109 109),Z1341,Z1341⟩,⟨(R u43 Z2250 43),Z6424,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6979,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4654,Z7804,(R u12 Z559 12)⟩,⟨Z1614,(R Z5703 u117 117),Z1614,Z1614⟩,⟨(R Z2452 u107 107),Z6680,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3527,(R Z7129 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u12 Z775 12),(R Z5035 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1823,(R Z5988 u68 68),Z1823,Z1823⟩,⟨Z2665,(R (R Z6784 u68 68) u80 80),Z2665,Z2665⟩,⟨Z3735,(R Z7252 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,(R Z4091 u109 109),(R Z7463 u80 80),Z194⟩,⟨Z1124,(R Z5218 u117 117),Z1124,Z1124⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6252,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨Z387,Z4366,Z7684,Z387⟩,⟨Z1379,Z5508,Z1379,Z1379⟩,⟨Z2285,Z6480,Z2285,Z2285⟩,⟨Z3328,Z7037,Z3328,Z3328⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4716 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5779 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6725 u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),(R Z6020 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2735,(R (R Z6808 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3778,Z7278,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,Z7326,(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5120 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u38 Z1933 38),Z6084,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2838,(R (R Z6841 u28 28) u68 68),Z2838,Z2838⟩⟩,⟨⟨Z294,(R (R Z4142 u20 20) u84 84),(R Z7512 u28 28),Z294⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z6326 u80 80),Z2177,Z2177⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6927,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4508,(R Z7744 u28 28),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5639 u117 117),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6552 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3433,Z7063,Z3433,Z3433⟩⟩,⟨⟨(R Z699 u80 80),Z4954,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1736,(R Z5839 u117 117),Z1736,Z1736⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6748 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3644,(R Z7195 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7387,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5151 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),Z6148,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6860 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4184 u20 20) u84 84),Z7572,(R u71 Z319 71)⟩,⟨Z1222,(R Z5435 u109 109),Z1222,Z1222⟩,⟨(R u43 Z2210 43),Z6376,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3207 126),Z6953,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4628 u109 109),Z7776,(R Z540 u76 76)⟩,⟨Z1586,(R (R Z5683 u109 109) u117 117),Z1586,Z1586⟩,⟨(R u43 Z2407 43),Z6620,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3489,Z7089,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z5000,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u43 Z1782 43),(R Z5958 u68 68),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2637 u52 52),(R Z6767 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3707,Z7227,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4051 u20 20) u84 84),(R Z7440 u80 80),(R Z87 u68 68)⟩,⟨Z1106,(R (R Z5178 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u38 Z2041 38),Z6204,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R Z7643 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5481 u109 109),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,⟨(R Z3259 u128 128),(R Z6994 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4671,Z7819,(R (R u12 Z571 12) u28 28)⟩,⟨Z1633,(R Z5762 u109 109),Z1633,Z1633⟩,⟨Z2459,Z6700,Z2459,Z2459⟩,⟨Z3545,(R Z7133 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5996 u68 68),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6788 u68 68) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3741,Z7259,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,(R Z7469 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z5241,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6268,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z6902 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4439 u109 109),(R Z7693 u28 28),(R u1 Z398 1)⟩,⟨Z1387,(R Z5594 u117 117),Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6496 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3341,(R Z7043 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4906 u20 20) u84 84),Z654,Z654⟩,⟨(R u65 Z1689 65),Z5788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z6731 u68 68),Z2507,Z2507⟩,⟨Z3591,Z7163,Z3591,Z3591⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1873 38),Z6036,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2743 u61 61),(R Z6813 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3786,Z7283,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7355 u28 28),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5125 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1946 38),Z6104,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2850 u56 56),(R (R Z6845 u28 28) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7523 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,(R Z6336 u80 80),Z2186,Z2186⟩,⟨Z3107,(R Z6934 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z484,(R Z4560 u109 109),(R Z7750 u28 28),Z484⟩,⟨(R u126 Z1542 126),(R Z5648 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2364 62),Z6572,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,(R Z7071 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z703,(R Z4962 u117 117),Z703,Z703⟩,⟨(R Z1759 u102 102),Z5845,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2602 116),(R Z6753 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3653,(R Z7199 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R (R Z7413 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5156 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6168,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2920 120),(R Z6865 u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4196,(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5442,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,⟨Z3211,(R Z6961 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4636 u109 109) u117 117),Z7783,(R Z545 u107 107)⟩,⟨Z1598,(R Z5689 u117 117),Z1598,Z1598⟩,⟨Z2417,Z6638,Z2417,Z2417⟩,⟨Z3500,(R Z7097 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z5966 u68 68),Z1814,Z1814⟩,⟨(R u116 Z2646 116),(R Z6773 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,Z7235,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4062,(R (R Z7447 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨(R u120 Z2073 120),Z6216,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2960 121),Z6889,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,Z7654,(R u7 Z341 7)⟩,⟨Z1370,Z5489,Z1370,Z1370⟩,⟨(R u12 Z2258 12),Z6452,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z609 29),Z4687,Z7827,(R u29 Z609 29)⟩,⟨(R Z1654 u128 128),Z5768,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2477 u64 64),(R Z6715 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z7142,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z6004 u68 68),Z1845,Z1845⟩,⟨(R u116 Z2706 116),(R Z6795 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3757,Z7267,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4115,(R Z7474 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5246,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u58 58),Z6284,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6909,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,Z7714,(R u65 Z421 65)⟩,⟨Z1391,(R Z5613 u117 117),Z1391,Z1391⟩,⟨Z2304,Z6514,Z2304,Z2304⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨Z667,(R (R (R Z4913 u20 20) u84 84) u109 109),Z667,Z667⟩,⟨(R u65 Z1698 65),(R Z5821 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z6735 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7175,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5090 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z6048,Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6821 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,(R Z7295 u80 80),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R Z7301 u80 80),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z5097 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1925 38),Z6060,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6831 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z264,(R (R Z4122 u20 20) u84 84),(R Z7483 u80 80),Z264⟩,⟨(R u7 Z1146 7),Z5253,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,(R Z6304 u80 80),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R Z7736 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5628 u109 109) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2318 u61 61),(R Z6534 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3378,Z7056,Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z4919 u20 20) u84 84),Z683,Z683⟩,⟨Z1706,(R Z5827 u109 109),Z1706,Z1706⟩,⟨(R Z2556 u117 117),(R Z6740 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R Z7188 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7364,(R u65 Z29 65)⟩,⟨Z1024,(R (R Z5132 u20 20) u84 84),Z1024,Z1024⟩,⟨(R u7 Z1981 7),Z6124,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2860 120),(R Z6851 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4167 u20 20) u84 84),Z7533,(R u7 Z310 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5299 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u43 Z2196 43),Z6356,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6940 u80 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4582,(R Z7759 u28 28),(R Z491 u90 90)⟩,⟨(R u29 Z1557 29),Z5667,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2390 126),Z6586,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R Z7076 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R Z4987 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u102 102),(R Z5858 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2626,(R Z6758 u68 68),Z2626,Z2626⟩,⟨Z3668,Z7211,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R (R Z7424 u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1089,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1089,Z1089⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6871 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4224 u109 109),(R Z7596 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5450 u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2247 43),(R Z6412 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6976,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4647 u109 109),Z7798,(R u12 Z553 12)⟩,⟨Z1604,Z5696,Z1604,Z1604⟩,⟨(R (R Z2449 u107 107) u109 109),Z6664,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z770 12),(R Z5031 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1819,(R Z5980 u68 68),Z1819,Z1819⟩,⟨Z2656,(R (R Z6780 u68 68) u80 80),Z2656,Z2656⟩,⟨Z3722,(R Z7249 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4083,(R Z7455 u80 80),(R u12 Z152 12)⟩,⟨Z1119,(R (R Z5192 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6236 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6894,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4354 u117 117),Z7674,(R u71 Z364 71)⟩,⟨Z1376,Z5502,Z1376,Z1376⟩,⟨Z2279,Z6470,Z2279,Z2279⟩,⟨Z3325,Z7016,Z3325,Z3325⟩⟩,⟨⟨(R Z646 u93 93),Z4707,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z5775 u117 117),Z1659,Z1659⟩,⟨Z2485,(R Z6720 u68 68),Z2485,Z2485⟩,⟨Z3569,Z7152,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5060 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1852 116),(R Z6014 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2729,(R Z6802 u68 68),Z2729,Z2729⟩,⟨Z3763,Z7274,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7309,(R u1 Z16 1)⟩,⟨Z917,(R (R Z5115 u20 20) u84 84),Z917,Z917⟩,⟨(R u38 Z1929 38),Z6076,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2825,(R Z6835 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4130 u20 20) u84 84),Z7505,Z268⟩,⟨(R u71 Z1161 71),(R Z5269 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z6316 u80 80),Z2171,Z2171⟩,⟨(R Z3069 u107 107),Z6924,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4499 u117 117),(R Z7741 u28 28),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5634 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R Z6546 u28 28),Z2348,Z2348⟩,⟨Z3386,Z7060,Z3386,Z3386⟩⟩,⟨⟨Z687,(R Z4929 u109 109),Z687,Z687⟩,⟨(R u38 Z1725 38),(R (R Z5833 u109 109) u117 117),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6744 u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3620,(R (R Z7192 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7383,(R u65 Z33 65)⟩,⟨(R u29 Z1038 29),(R (R Z5137 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6857 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7557,(R u7 Z316 7)⟩,⟨Z1210,(R Z5308 u117 117),Z1210,Z1210⟩,⟨(R u43 Z2206 43),Z6368,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z4624 u109 109),(R Z7765 u28 28),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1578,(R Z5680 u109 109),Z1578,Z1578⟩,⟨(R u43 Z2402 43),Z6602,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3472,Z7082,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4995,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u43 Z1770 43),(R Z5871 u117 117),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2633,(R Z6763 u68 68),Z2633,Z2633⟩,⟨Z3689,Z7221,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R (R Z7434 u28 28) u80 80),(R u65 Z69 65)⟩,⟨Z1103,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1103,Z1103⟩,⟨Z2024,(R Z6196 u28 28),Z2024,Z2024⟩,⟨(R u121 Z2953 121),(R Z6878 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4236,(R Z7633 u28 28),(R u71 Z333 71)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6428,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3254,(R Z6982 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z561 12),(R Z4659 u117 117),Z7808,(R u12 Z561 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5704 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6686,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3531,(R Z7130 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z777 12),Z5036,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1825,(R (R Z5990 u28 28) u68 68),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6785 u68 68) u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3737,(R Z7253 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4092 u109 109),(R Z7464 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,Z5221,Z1125,Z1125⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6256 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3019 57),Z6898,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R Z7688 u28 28),(R u1 Z389 1)⟩,⟨Z1381,Z5588,Z1381,Z1381⟩,⟨(R Z2289 u107 107),Z6484,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3333,(R Z7038 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4730,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),Z5781,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6726 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩,⟨⟨Z859,(R (R Z5066 u20 20) u84 84),Z859,Z859⟩,⟨(R u116 Z1861 116),(R Z6028 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2738,(R Z6810 u68 68),Z2738,Z2738⟩,⟨Z3780,Z7279,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7337,(R u65 Z20 65)⟩,⟨Z943,(R (R Z5121 u20 20) u84 84),Z943,Z943⟩,⟨(R u38 Z1934 38),Z6092,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2839,(R (R Z6842 u28 28) u68 68),Z2839,Z2839⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4144 u20 20) u84 84),Z7517,(R Z295 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5285 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,(R Z6328 u80 80),Z2180,Z2180⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6928,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4510,(R Z7745 u28 28),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5642,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2358 62),(R Z6554 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3437,Z7064,Z3437,Z3437⟩⟩,⟨⟨(R Z700 u80 80),Z4956,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1746,Z5841,Z1746,Z1746⟩,⟨(R u116 Z2589 116),(R (R Z6749 u68 68) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z7196 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R (R Z7401 u28 28) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5152 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z6152,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2914 120),(R Z6862 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4186 u20 20) u84 84),(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5437,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2212 43),Z6380,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3208 126),Z6954,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4630 u109 109),Z7778,(R (R Z541 u76 76) u107 107)⟩,⟨Z1588,(R Z5685 u109 109),Z1588,Z1588⟩,⟨Z2409,Z6632,Z2409,Z2409⟩,⟨Z3491,Z7091,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z742 71),Z5001,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R Z5960 u68 68),Z1788,Z1788⟩,⟨(R u116 Z2642 116),(R (R Z6769 u28 28) u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3708,(R Z7228 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u20 20) u84 84),(R (R Z7444 u28 28) u80 80),Z88⟩,⟨Z1107,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1107,Z1107⟩,⟨(R Z2055 u56 56),Z6208,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4252,(R Z7645 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5482 u109 109),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u12 Z2255 12),Z6440,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3260 u128 128),(R Z6995 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z599,Z4672,Z7820,Z599⟩,⟨Z1634,(R (R Z5764 u109 109) u117 117),Z1634,Z1634⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,⟨Z3546,(R Z7134 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z5041,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5998 u68 68),Z1833,Z1833⟩,⟨(R u116 Z2700 116),(R (R Z6789 u68 68) u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3750,Z7261,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4105 u117 117),(R Z7470 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6270,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4443,Z7699,(R u1 Z405 1)⟩,⟨Z1388,Z5596,Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u107 107),Z6500,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨Z656,(R (R Z4908 u20 20) u84 84),Z656,Z656⟩,⟨(R u65 Z1692 65),(R Z5817 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6732 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z5071 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1876 38),Z6040,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R Z2744 u61 61),(R Z6814 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,Z7287,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5126 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1948 38),(R Z6110 u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 Z2856 120),(R (R Z6847 u28 28) u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7524 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R Z5290 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,(R Z6340 u80 80),Z2187,Z2187⟩,⟨(R u116 Z3117 116),(R (R Z6936 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4564,(R Z7751 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z5649 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6576,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3447,(R (R Z7072 u28 28) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u80 80),Z4964,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1760 u102 102),Z5846,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2605,(R (R Z6754 u28 28) u68 68),Z2605,Z2605⟩,⟨Z3654,Z7203,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7416 u80 80),(R u1 Z41 1)⟩,⟨Z1077,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6172,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6866 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4215,(R Z7591 u28 28),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5446 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2243 43),Z6400,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3228,Z6965,Z3228,Z3228⟩⟩,⟨⟨(R u12 Z547 12),(R Z4642 u109 109),Z7784,(R u12 Z547 12)⟩,⟨(R Z1600 u93 93),Z5691,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2425,Z6644,Z2425,Z2425⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R Z5017 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),(R Z5968 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2647 116),(R Z6774 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3715,Z7241,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R Z5185 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u120 Z2075 120),Z6218,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4338 u109 109),Z7661,(R u7 Z342 7)⟩,⟨Z1372,Z5492,Z1372,Z1372⟩,⟨Z2259,(R Z6456 u28 28),Z2259,Z2259⟩,⟨Z3319,Z7004,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z615 29),Z4690,Z7829,(R u29 Z615 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5769,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2479 u64 64),(R (R Z6716 u68 68) u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z7145,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z6006 u68 68),Z1846,Z1846⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6796 u28 28) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3758,Z7268,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,Z4116,(R Z7475 u80 80),Z247⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u58 58),Z6292,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4466,Z7727,(R u65 Z422 65)⟩,⟨Z1392,Z5615,Z1392,Z1392⟩,⟨Z2306,Z6516,Z2306,Z2306⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4914 u20 20) u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5822 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6736 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7178 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z897,(R (R Z5092 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z1919 u102 102) u109 109),Z6052,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6822 u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3805,(R (R Z7297 u28 28) u80 80),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R Z7302 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1926 38),(R Z6062 u28 28),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6832 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4123 u20 20) u84 84),(R Z7485 u80 80),(R u38 Z265 38)⟩,⟨(R u7 Z1148 7),(R Z5254 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z6308 u80 80),Z2166,Z2166⟩,⟨(R u121 Z3055 121),Z6921,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4488,(R Z7737 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5630 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2319 u61 61),(R Z6536 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3382,Z7057,Z3382,Z3382⟩⟩,⟨⟨Z684,(R (R Z4920 u20 20) u84 84),Z684,Z684⟩,⟨Z1712,(R (R Z5828 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2560,(R Z6741 u68 68),Z2560,Z2560⟩,⟨Z3616,(R Z7189 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7372,(R u65 Z30 65)⟩,⟨(R u29 Z1025 29),(R (R Z5133 u20 20) u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1984 7),Z6128,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,(R Z6852 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4168 u20 20) u84 84),Z7547,(R u7 Z311 7)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2198 43),Z6358,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3197 126),(R Z6941 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4583,(R Z7760 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1560,(R Z5668 u117 117),Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z6588,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,(R Z7077 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4989,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5859 u117 117),Z1765,Z1765⟩,⟨Z2629,(R Z6759 u68 68),Z2629,Z2629⟩,⟨Z3670,(R Z7217 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3903 u20 20) u84 84),(R Z7427 u80 80),(R u65 Z66 65)⟩,⟨Z1092,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1092,Z1092⟩,⟨(R u71 Z2021 71),Z6188,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6873 u68 68),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4226,Z7599,(R u71 Z330 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5452,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u43 Z2248 43),Z6416,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6977,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4648 u109 109),Z7799,(R u12 Z555 12)⟩,⟨(R Z1605 u93 93),(R Z5698 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6672,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3521,Z7122,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5032 u109 109) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1820,(R Z5984 u68 68),Z1820,Z1820⟩,⟨Z2658,(R (R Z6782 u68 68) u80 80),Z2658,Z2658⟩,⟨Z3724,(R Z7250 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4084,(R Z7457 u80 80),(R u12 Z159 12)⟩,⟨Z1121,Z5210,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6895,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4356 u117 117),Z7675,(R u71 Z370 71)⟩,⟨Z1377,(R Z5504 u117 117),Z1377,Z1377⟩,⟨Z2280,Z6472,Z2280,Z2280⟩,⟨Z3326,Z7018,Z3326,Z3326⟩⟩,⟨⟨(R Z647 u109 109),(R Z4714 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z6723 u68 68),Z2491,Z2491⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5061 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R Z6016 u68 68),Z1855,Z1855⟩,⟨Z2731,(R Z6803 u68 68),Z2731,Z2731⟩,⟨Z3775,Z7275,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7314,(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5117 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1930 38),Z6080,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2836,(R (R Z6839 u28 28) u68 68),Z2836,Z2836⟩⟩,⟨⟨Z287,(R (R Z4137 u20 20) u84 84),Z7506,Z287⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,(R Z6322 u80 80),Z2173,Z2173⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4500 u117 117),(R Z7742 u28 28),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u29 Z1461 29),Z5636,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2351 62),(R Z6548 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩,⟨⟨Z695,(R Z4933 u117 117),Z695,Z695⟩,⟨Z1726,(R (R Z5834 u109 109) u117 117),Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6745 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3633,(R Z7193 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7384,(R u65 Z34 65)⟩,⟨(R u29 Z1041 29),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2908 120),(R Z6858 u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7561,(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R Z5309 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2207 43),Z6370,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3205 126),(R Z6949 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4626 u109 109),Z7769,(R u43 (R u12 Z503 12) 43)⟩,⟨Z1584,(R Z5681 u109 109),Z1584,Z1584⟩,⟨Z2404,Z6610,Z2404,Z2404⟩,⟨Z3473,(R Z7085 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),Z4996,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u43 Z1773 43),(R Z5954 u68 68),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2634 u52 52),(R (R Z6764 u68 68) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,Z7223,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4049 u20 20) u84 84),(R Z7437 u80 80),(R u65 Z70 65)⟩,⟨Z1104,(R (R Z5176 u20 20) u84 84),Z1104,Z1104⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨(R u121 Z2954 121),(R Z6880 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4239 u117 117),Z7637,Z334⟩,⟨Z1360,Z5468,Z1360,Z1360⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6430,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3257,Z6988,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z564 12),(R Z4660 u117 117),Z7812,(R u12 Z564 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5707,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6688,Z2454,Z2454⟩,⟨Z3533,(R Z7131 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨Z1827,(R (R Z5992 u28 28) u68 68),Z1827,Z1827⟩,⟨(R u116 Z2694 116),(R (R Z6786 u68 68) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3738,(R Z7254 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R Z7465 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5235,Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z6260,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R Z7690 u28 28),(R u1 Z392 1)⟩,⟨Z1384,Z5591,Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u107 107),Z6492,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3337,Z7041,Z3337,Z3337⟩⟩,⟨⟨Z652,Z4731,Z652,Z652⟩,⟨(R u1 Z1677 1),(R Z5784 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6727 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3579,Z7159,Z3579,Z3579⟩⟩,⟨⟨Z864,(R (R Z5067 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1866 u68 68),Z6030,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2740 u61 61),(R Z6811 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,Z7280,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7347,(R u65 Z21 65)⟩,⟨Z958,(R (R Z5122 u20 20) u84 84),Z958,Z958⟩,⟨(R u38 Z1937 38),Z6100,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2848 u56 56),(R (R Z6843 u28 28) u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4150 u20 20) u84 84),Z7518,(R Z296 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5286 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R Z6332 u80 80),Z2183,Z2183⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6929,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4558 u109 109),(R Z7748 u28 28),(R u26 Z459 26)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5643 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2360 62),(R Z6560 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,Z7065,Z3441,Z3441⟩⟩,⟨⟨(R Z701 u80 80),(R Z4958 u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1752,Z5842,Z1752,Z1752⟩,⟨(R u116 Z2590 116),(R Z6750 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3649,(R Z7197 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7405 u80 80),(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6154,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6863 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4187 u20 20) u84 84),(R Z7588 u28 28),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5439 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2213 43),Z6382,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3209 126),Z6955,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4634 u109 109) u117 117),Z7779,(R (R Z543 u76 76) u107 107)⟩,⟨Z1589,(R Z5686 u109 109),Z1589,Z1589⟩,⟨(R u43 Z2413 43),Z6634,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3495,Z7094,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z745 71),(R Z5013 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R Z5962 u68 68),Z1792,Z1792⟩,⟨(R u116 Z2643 116),(R Z6770 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3710,Z7232,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4054,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5181 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u120 Z2062 120),Z6210,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2958 121),(R Z6886 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4319,(R Z7646 u28 28),(R u7 Z339 7)⟩,⟨Z1368,(R Z5486 u109 109),Z1368,Z1368⟩,⟨Z2256,Z6448,Z2256,Z2256⟩,⟨(R Z3261 u128 128),(R Z6996 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u29 Z605 29),(R Z4679 u117 117),Z7823,(R u29 Z605 29)⟩,⟨Z1637,(R Z5766 u109 109),Z1637,Z1637⟩,⟨Z2463,(R Z6713 u68 68),Z2463,Z2463⟩,⟨Z3547,Z7139,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z6000 u68 68),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6790 u68 68) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3754,Z7265,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4108 u117 117),(R Z7471 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6272,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6905,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,Z7705,(R u65 Z415 65)⟩,⟨Z1389,Z5597,Z1389,Z1389⟩,⟨(R Z2294 u76 76),Z6508,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3352,Z7045,Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R Z4909 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5818 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R (R Z6733 u68 68) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7169,Z3594,Z3594⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5072 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1879 38),(R Z6044 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2745 u61 61),(R Z6818 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3789,Z7289,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7357 u28 28),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5128 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1949 38),(R Z6112 u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 Z2857 120),(R Z6848 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4162 u20 20) u84 84),(R Z7526 u28 28),(R u7 Z303 7)⟩,⟨Z1177,(R Z5294 u117 117),Z1177,Z1177⟩,⟨Z2188,(R Z6348 u80 80),Z2188,Z2188⟩,⟨(R Z3120 u128 128),(R Z6937 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4567,(R Z7754 u28 28),(R Z488 u76 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5652,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2367 62),Z6578,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,(R Z7073 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z705,Z4979,Z705,Z705⟩,⟨(R Z1761 u102 102),(R Z5848 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2611,(R Z6755 u68 68),Z2611,Z2611⟩,⟨Z3656,Z7204,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7417 u80 80),(R u1 Z42 1)⟩,⟨Z1079,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6176 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6868 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4216,(R Z7592 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5447,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2244 43),Z6404,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3229,Z6966,Z3229,Z3229⟩⟩,⟨⟨(R u12 Z548 12),(R Z4643 u109 109),Z7787,(R u12 Z548 12)⟩,⟨(R Z1601 u93 93),Z5692,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2435,Z6652,Z2435,Z2435⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R (R Z5972 u68 68) u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2649 116),(R Z6775 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3716,Z7242,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5186 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u120 Z2076 120),Z6220,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4340 u109 109),Z7662,(R u7 Z343 7)⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨(R u12 Z2260 12),Z6460,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3320,Z7009,Z3320,Z3320⟩⟩,⟨⟨(R u29 Z618 29),Z4702,Z7831,(R u29 Z618 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5770 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2480 u64 64),(R Z6717 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z5053 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),(R Z6008 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6799 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3759,Z7269,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z261,Z4118,(R Z7476 u80 80),Z261⟩,⟨(R u7 Z1141 7),(R Z5250 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z6294 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6913,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R Z7733 u28 28),(R u65 Z424 65)⟩,⟨Z1393,(R Z5625 u109 109),Z1393,Z1393⟩,⟨Z2310,Z6518,Z2310,Z2310⟩,⟨Z3373,Z7049,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4915 u20 20) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1701 65),(R Z5823 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z6737 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7181,Z3611,Z3611⟩⟩,⟨⟨Z909,(R (R (R Z5094 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6054,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 Z2781 62),(R Z6823 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z7298 u80 80),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7303 u80 80),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z5100 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1927 38),Z6068,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6833 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4124 u20 20) u84 84),(R Z7491 u28 28),(R u38 Z266 38)⟩,⟨(R u7 Z1149 7),Z5256,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,(R (R Z6310 u28 28) u80 80),Z2167,Z2167⟩,⟨(R u121 Z3057 121),(R Z6922 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z436,Z4494,(R Z7738 u28 28),Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5631 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u61 61),(R Z6538 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3384,(R Z7058 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z685,Z4925,Z685,Z685⟩,⟨(R u38 Z1723 38),(R Z5830 u109 109),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2570,(R Z6742 u68 68),Z2570,Z2570⟩,⟨Z3618,(R Z7190 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7377,(R u65 Z31 65)⟩,⟨(R u29 Z1028 29),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,(R Z6853 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4170 u20 20) u84 84),Z7548,(R u7 Z314 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5305,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u43 Z2200 43),Z6360,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3198 126),(R Z6942 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z493,Z4587,(R Z7762 u28 28),Z493⟩,⟨(R u29 Z1566 29),Z5670,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6592,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3470,(R Z7078 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z4992,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 Z1767 43),(R Z5864 u117 117),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2631,(R Z6760 u68 68),Z2631,Z2631⟩,⟨Z3675,Z7219,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3942 u109 109),(R Z7428 u80 80),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5172 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u71 Z2022 71),Z6192,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6874 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,Z7615,(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5453,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6420,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6978,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),Z4651,Z7800,(R u12 Z557 12)⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R Z2451 u109 109),Z6674,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3524,(R Z7128 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z774,(R Z5034 u109 109),Z774,Z774⟩,⟨Z1822,(R Z5986 u68 68),Z1822,Z1822⟩,⟨Z2659,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2659,Z2659⟩,⟨Z3733,(R Z7251 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4090 u109 109),(R Z7461 u80 80),(R Z164 u20 20)⟩,⟨Z1123,(R Z5214 u109 109),Z1123,Z1123⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6248,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6896,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4362,Z7682,(R (R Z386 u68 68) u80 80)⟩,⟨Z1378,(R Z5505 u117 117),Z1378,Z1378⟩,⟨Z2282,Z6476,Z2282,Z2282⟩,⟨Z3327,Z7026,Z3327,Z3327⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4715 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),Z5778,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u128 128),(R Z6724 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3572,Z7154,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5063 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1856 116),(R Z6018 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2732,(R Z6806 u68 68),Z2732,Z2732⟩,⟨Z3776,Z7277,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1931 38),Z6082,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2837,(R (R Z6840 u28 28) u68 68),Z2837,Z2837⟩⟩,⟨⟨Z290,(R (R Z4139 u20 20) u84 84),Z7508,Z290⟩,⟨(R u71 Z1165 71),(R Z5273 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,(R Z6324 u80 80),Z2175,Z2175⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6926,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4506,(R Z7743 u28 28),(R u12 Z453 12)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5638,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2354 62),(R Z6550 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩,⟨⟨Z696,Z4935,Z696,Z696⟩,⟨(R u38 Z1729 38),(R Z5837 u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2585 u58 58),(R Z6747 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,(R Z7194 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7385,Z35⟩,⟨Z1046,(R (R Z5150 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6859 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4182 u20 20) u84 84),(R Z7568 u28 28),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),Z5312,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2209 43),Z6374,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3206 126),Z6952,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z531,(R Z4627 u109 109),Z7772,Z531⟩,⟨Z1585,(R Z5682 u109 109),Z1585,Z1585⟩,⟨(R u43 Z2406 43),Z6614,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3488,Z7088,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z4998 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u43 Z1779 43),(R Z5956 u68 68),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2635 u52 52),(R Z6766 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,Z7224,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4050 u20 20) u84 84),(R Z7438 u80 80),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z5177 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u38 Z2031 38),Z6202,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2955 121),(R Z6882 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),Z7639,(R u7 Z335 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5471,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,⟨(R Z3258 u128 128),(R Z6993 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4670,Z7814,(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5761 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2456,Z6690,Z2456,Z2456⟩,⟨Z3534,(R Z7132 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z5038 u117 117),Z811,Z811⟩,⟨Z1829,(R Z5994 u68 68),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6787 u68 68) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,(R Z7256 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R Z7468 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5239 u109 109),Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z6264,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6901,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4438 u109 109),(R Z7691 u28 28),(R u1 Z396 1)⟩,⟨Z1386,Z5592,Z1386,Z1386⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6494 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨Z653,(R (R Z4904 u20 20) u84 84),Z653,Z653⟩,⟨(R u1 Z1678 1),(R Z5785 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6730 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3589,Z7160,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5068 u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R Z6812 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3784,Z7282,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7354 u28 28),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1945 38),Z6102,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2849 u56 56),(R (R Z6844 u28 28) u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4151 u20 20) u84 84),(R Z7522 u28 28),(R Z297 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5287 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,(R Z6334 u80 80),Z2185,Z2185⟩,⟨(R u116 Z3106 116),Z6931,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z473,(R Z4559 u109 109),(R Z7749 u28 28),Z473⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6568 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3443,(R Z7070 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z702 u80 80),Z4961,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1758,(R Z5843 u117 117),Z1758,Z1758⟩,⟨(R u116 Z2598 116),(R Z6751 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3651,(R Z7198 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7407 u80 80),(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5155 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z6160,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6864 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4188 u20 20) u84 84),(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5441,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2214 43),Z6386,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6958,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4635 u109 109) u117 117),Z7782,(R (R Z544 u76 76) u107 107)⟩,⟨Z1597,Z5687,Z1597,Z1597⟩,⟨Z2415,Z6636,Z2415,Z2415⟩,⟨Z3498,Z7096,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R Z5964 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2645 116),(R Z6772 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,Z7234,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R Z5182 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u120 Z2064 120),Z6212,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2959 121),Z6888,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R Z7648 u28 28),(R u7 Z340 7)⟩,⟨Z1369,(R Z5487 u109 109),Z1369,Z1369⟩,⟨(R u12 Z2257 12),Z6450,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3317,(R Z6997 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4686,Z7824,Z606⟩,⟨Z1643,(R Z5767 u109 109),Z1643,Z1643⟩,⟨(R Z2475 u64 64),(R Z6714 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,Z7141,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),(R Z5047 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1839 u52 52),(R Z6002 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6794 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3756,Z7266,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4113,(R Z7473 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4456 u117 117),Z7708,(R u65 Z418 65)⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨Z2297,Z6512,Z2297,Z2297⟩,⟨Z3353,Z7046,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4911 u20 20) u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6734 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7173 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5089 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1885,Z6046,Z1885,Z1885⟩,⟨Z2772,(R (R Z6819 u28 28) u68 68),Z2772,Z2772⟩,⟨Z3801,(R Z7294 u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7358 u28 28),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5130 u20 20) u84 84) u109 109),Z969,Z969⟩,⟨(R u38 Z1950 38),Z6114,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2858 120),(R Z6849 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4163 u20 20) u84 84),(R Z7528 u28 28),(R u7 Z304 7)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R u43 Z2191 43),Z6352,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6938 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4575 u117 117),(R Z7755 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z5664 u109 109),Z1553,Z1553⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6580,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3454,(R Z7074 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z707 7),(R Z4983 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,(R Z5849 u117 117),Z1762,Z1762⟩,⟨Z2613,(R Z6756 u68 68),Z2613,Z2613⟩,⟨Z3658,(R Z7205 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R Z7419 u80 80),(R u1 Z43 1)⟩,⟨Z1082,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z6178,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6869 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4221 u109 109),(R Z7593 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5448,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2245 43),Z6408,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3230,(R Z6972 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u12 Z550 12),(R Z4644 u109 109),Z7791,(R u12 Z550 12)⟩,⟨(R Z1602 u93 93),Z5693,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2437,Z6656,Z2437,Z2437⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u80 80),(R Z5029 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1817 u107 107),(R Z5974 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2651,(R Z6776 u68 68),Z2651,Z2651⟩,⟨Z3718,Z7244,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1116,Z1116⟩,⟨(R Z2078 u102 102),Z6224,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4344,Z7667,(R u7 Z344 7)⟩,⟨Z1374,Z5498,Z1374,Z1374⟩,⟨(R u12 Z2261 12),Z6464,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3321,Z7011,Z3321,Z3321⟩⟩,⟨⟨Z621,Z4704,Z7843,Z621⟩,⟨(R (R Z1657 u80 80) u128 128),Z5772,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2481,(R Z6718 u68 68),Z2481,Z2481⟩,⟨Z3566,Z7147,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z5056,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R Z6010 u68 68),Z1849,Z1849⟩,⟨Z2722,(R Z6800 u68 68),Z2722,Z2722⟩,⟨Z3760,Z7271,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4120,(R Z7478 u80 80),(R u38 Z262 38)⟩,⟨(R u7 Z1143 7),Z5251,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u58 58),(R Z6296 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3045 121),Z6918,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4482 u109 109),(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨Z1427,(R Z5626 u109 109),Z1427,Z1427⟩,⟨Z2313,Z6524,Z2313,Z2313⟩,⟨Z3375,Z7050,Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4916 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5095 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6056,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6825 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3809,(R Z7299 u80 80),Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37461 ok37461)
