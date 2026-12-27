import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s26122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937269984591883) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 8412616123096857378880) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270217) (lf 747672311913824264) (lf 14564270217) (lf 14564270217)) (node (lf 3178761) (lf 972885278631592004) (lf 3178761) (lf 3178761))) (node (node (lf 24740957921293) (lf 8043681221830785957916) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 8486511200076538052698) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972894631594852500) (lf 7969714092754625363980) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522871)) (node (node (lf 10537312403) (lf 8265123224305089069100) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 138001997414426) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181459491) (lf 8781541974282720559126) (lf 7181459491) (lf 7181459491)) (lf 3285391)) (node (node (lf 990895282853224596) (lf 8486340043499488362550) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5570650179) (lf 138001997692998) (lf 5570650179) (lf 5570650179)) (node (lf 958563) (lf 792724800862027814) (lf 958563) (lf 958563)) (lf 116553870114827))) (node (node (node (lf 1597575) (lf 1035947767908483083) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 8486484164185122619456) (lf 2617548809) (lf 2617548809)) (node (lf 22280749068) (lf 7231979435594699227144) (lf 22280749068) (lf 22280749068)) (lf 3195157)) (node (node (lf 647179) (lf 8412724189696705167388) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1130496974085505032) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 675621309711040532) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 14563860629) (lf 100062672109620) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 1130494776941264932) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 125909249589412) (lf 107764488110106) (lf 125909249589412) (lf 125909249589412)) (lf 3539325)) (node (node (lf 12819112095) (lf 8043735279319965663286) (lf 12819112095) (lf 12819112095)) (node (lf 6778691653) (lf 666607513386516488) (lf 6778691653) (lf 6778691653)) (node (lf 1728691) (lf 891803992664358950) (lf 1728691) (lf 1728691)) (lf 954863185889493046))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 8265123239698251857992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695945) (lf 8781623031379431981064) (lf 1695945) (lf 1695945)) (lf 3522845)) (node (node (lf 7600842271574581133446) (lf 7084369473998944649260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1130514566540247052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107521051) (lf 828753600833699860) (lf 6107521051) (lf 6107521051)) (lf 3424597)) (node (node (lf 14564139145) (lf 981894675969933364) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 1130514568285077542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 855771897110446112) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 981870486713761803)) (node (node (lf 15101075617) (lf 8486529194683838267446) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 675614717875765256) (lf 56630687948871) (lf 56630687948871)) (node (lf 2015416) (lf 891809490222497840) (lf 2015416) (lf 2015416)) (lf 981886979388424203))) (node (node (node (lf 1368199) (lf 7822239228152575868956) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (lf 3440941)) (node (node (lf 1319057) (lf 900814489246040108) (lf 1319057) (lf 1319057)) (node (lf 1387172460461703204) (lf 1130500273559961622) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794715) (lf 720658405899059222) (lf 794715) (lf 794715)) (lf 3375461)) (node (node (lf 18143888236565) (lf 1008926169741606964) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 138000521297968) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941733) (lf 882806693040783396) (lf 1941733) (lf 1941733)) (lf 981879286095626284)) (node (node (lf 8338730055520019054755) (lf 8412670162993851039802) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 720650714149552136) (lf 40136939708425) (lf 40136939708425)) (node (lf 909375) (lf 130854232637544) (lf 909375) (lf 909375)) (lf 1008911876090232843)))) (node (node (node (node (lf 286739) (lf 119856096297046) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 8043735284817523802176) (lf 6912532515) (lf 6912532515)) (node (lf 7181393995) (lf 7305676339897124077576) (lf 7181393995) (lf 7181393995)) (node (lf 3326217) (lf 972886378143219782) (lf 3326217) (lf 3326217))) (node (node (lf 95118293049477) (lf 8412670146501176623132) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1035947768177016922) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587159) (lf 6493992581253686394892) (lf 48934106587159) (lf 48934106587159)) (lf 3473723)) (node (node (lf 954848892909928580) (lf 8486511174787770613804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 138004682096666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 747685501624123418) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 1302559) (lf 864791189785149494) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1130534362850115672) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 123151745187851))) (node (node (node (lf 1335443) (lf 119856096428122) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 8486529200181396406336) (lf 7046750217) (lf 7046750217)) (node (lf 647243) (lf 855758702970912776) (lf 647243) (lf 647243)) (lf 3227927)) (node (node (lf 1302673) (lf 1026906484061798428) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1130512367248523272) (lf 11745452199) (lf 11745452199)) (node (lf 1549291054346977352) (lf 765693303332225044) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3260743)) (node (node (lf 12416376969) (lf 102260353220660) (lf 12416376969) (lf 12416376969)) (node (lf 1126004373065261234) (lf 1130507971080994852) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029942616135) (lf 104460584468506) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 53330676293661) (lf 981884780365398070) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 828743704423596040) (lf 125908377215173) (lf 125908377215173)) (node (lf 958517) (lf 972868785957175334) (lf 958517) (lf 958517)) (lf 1008906378532012039))) (node (node (node (lf 10000375941) (lf 8412490002516081475612) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664867) (lf 8486511190180933402696) (lf 96218878664867) (lf 96218878664867)) (node (lf 1646737) (lf 5903624713299868942348) (lf 1646737) (lf 1646737)) (lf 3277089)) (node (node (lf 3288473613) (lf 8486322023603420708908) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1130491477332590612) (lf 11879686289) (lf 11879686289)) (node (lf 1126020867820241098) (lf 7305703368091958116372) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178841)) (node (node (lf 972878684649324680) (lf 109958276907060) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4228309023) (lf 138001058709546) (lf 4228309023) (lf 4228309023)) (node (lf 1108016365720617126) (lf 972865487422292000) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1026906486276390940)) (node (node (lf 2885984291) (lf 7822284280641524072506) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 792708304429334536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056379) (lf 891817192172601406) (lf 2056379) (lf 2056379)) (lf 1035930175722176523))) (node (node (node (lf 9740205138888510980100) (lf 7084387479601361141788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 1026937270387376212) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1744981) (lf 765688905285713932) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 1812111379) (lf 900814490588217388) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1130512368188047382) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 738672809240461334) (lf 1843297) (lf 1843297)) (lf 3506533)) (node (node (lf 1279039888305635340) (lf 1026943867054456884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 138002266783818) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960551) (lf 855774096133701668) (lf 7449960551) (lf 7449960551)) (lf 1035922479140667399)) (node (node (lf 55528894275619) (lf 102261695627322) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745221) (lf 7010501413119470108680) (lf 57730333745221) (lf 57730333745221)) (node (lf 3219847) (lf 7969885257028256448574) (lf 3219847) (lf 3219847)) (lf 1035933476740448320)))) (node (node (node (node (lf 1106053) (lf 126452897726550) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 954868681233039424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 7305703361494888349704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260685) (lf 1071967769371410506) (lf 3260685) (lf 3260685))) (node (node (lf 774704907479523466) (lf 1008892084881113116) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 138001460928574) (lf 4228259887) (lf 4228259887)) (node (lf 5839151175) (lf 828753600296828940) (lf 5839151175) (lf 5839151175)) (lf 3277119)) (node (node (lf 10256777044239291965446) (lf 864791188308672564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1130500274231050272) (lf 12953526455) (lf 12953526455)) (node (lf 13134604255219359170628) (lf 972865486348091418) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3187075)) (node (node (lf 270367) (lf 8486367065097252634678) (lf 270367) (lf 270367)) (node (lf 15235342531) (lf 630578716367486984) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 7305766428382346068006) (lf 2023651) (lf 2023651)) (lf 126450682724363))) (node (node (node (lf 872488965) (lf 1035951066443415563) (lf 872488965) (lf 872488965)) (node (lf 7046832137) (lf 8265096218100487585864) (lf 7046832137) (lf 7046832137)) (node (lf 909391) (lf 7969876220142187741192) (lf 909391) (lf 909391)) (lf 3162395)) (node (node (lf 1433739) (lf 900814488306352172) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 137998104739852) (lf 16040452263) (lf 16040452263)) (node (lf 14564368585) (lf 6051252713483388846100) (lf 14564368585) (lf 14564368585)) (lf 3244363)) (node (node (lf 12416458901) (lf 105558888153140) (lf 12416458901) (lf 12416458901)) (node (lf 12953559227) (lf 137999715991588) (lf 12953559227) (lf 12953559227)) (node (lf 61029808136231) (lf 738678306798600224) (lf 61029808136231) (lf 61029808136231)) (lf 85765396856843)) (node (node (lf 10805829789) (lf 100062672371766) (lf 10805829789) (lf 10805829789)) (node (lf 1026937276696404162) (lf 666607518621007880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974903) (lf 882798992432857130) (lf 974903) (lf 974903)) (lf 1026920779927552054))) (node (node (node (lf 13221666949) (lf 900805692213329948) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 981901273039814740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 3408169)) (node (node (lf 9731940489) (lf 8264979109117012951084) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1130507970007253012) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 101165002719252) (lf 15101305051) (lf 15101305051)) (lf 3440987)) (node (node (lf 50029725442067) (lf 1026937269984591924) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911309471) (lf 1130514568553513002) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274569) (lf 7453232293481722200100) (lf 7047274569) (lf 7047274569)) (lf 85771235967004)) (node (node (lf 11208532131) (lf 8412580091001303466042) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 909801896485797896) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056381) (lf 909834889216999492) (lf 2056381) (lf 2056381)) (lf 900825487650652224))) (node (node (node (lf 1138699) (lf 864776896133988380) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 119853881704534) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 909804095509053452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3424565)) (node (node (lf 5570256915) (lf 8412670155297269645356) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 137999446966298) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304993) (lf 7969741119849947774998) (lf 15101304993) (lf 15101304993)) (lf 3424615)) (node (node (lf 103914654638229) (lf 125351439925300) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 1130512370872401982) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927727) (lf 972867686445547556) (lf 7449927727) (lf 7449927727)) (lf 94567328989228)) (node (node (lf 6778429477) (lf 8412724206189379584058) (lf 6778429477) (lf 6778429477)) (node (lf 13490512069) (lf 8781388844198808289288) (lf 13490512069) (lf 13490512069)) (node (lf 3285391) (lf 909831585313407038) (lf 3285391) (lf 3285391)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597573) (lf 1008926169741606923) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1035933474257289280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 891813890416492552) (lf 981897982089117834) (lf 981897982089117834)) (lf 3260687)) (node (node (lf 385041) (lf 8265123215508996046876) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 137997836304392) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 855760901994168332) (lf 1777753) (lf 1777753)) (lf 3440961)) (node (node (lf 819742003734659206) (lf 981884780365135924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 1130512368859136032) (lf 1531963) (lf 1531963)) (node (lf 13134604255219358924836) (lf 855775192826560538) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3416479)) (node (node (lf 4228112407) (lf 8412616117599299239990) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 8781505954281794551846) (lf 2056403) (lf 2056403)) (lf 837769595577647158))) (node (node (node (lf 1409392645) (lf 125351439925259) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1008916274136924232) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 891787499989942280) (lf 13893198023) (lf 13893198023)) (lf 3391773)) (node (node (lf 1695879) (lf 1026915279751774252) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 1130496974353940492) (lf 4362477615) (lf 4362477615)) (node (lf 15101272265) (lf 7305631310497920057364) (lf 15101272265) (lf 15101272265)) (lf 3440973)) (node (node (lf 14564139157) (lf 1035933474257109044) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 101166210785318) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563297027211302) (lf 747685506053357600) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 864776894657298443)) (node (node (lf 12953329821) (lf 981884781439172662) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 7231799291609604079624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023655) (lf 101166881767472) (lf 2023655) (lf 2023655)) (lf 864793392365174842))) (node (node (node (lf 319495) (lf 1026906483658752028) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 116555346788436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (lf 3195179)) (node (node (lf 10805715081) (lf 8043645201829859950636) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1130491477466808342) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 882786897804951572) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 123151745466420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 1130507971886301232) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1630363545429098570) (lf 828759099465662500) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864785690750451723)) (node (node (lf 12013854883) (lf 8043681238323460374586) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 6125039683181291503624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 137454792966332) (lf 108864000032838) (lf 137454792966332) (lf 137454792966332)) (lf 105558888153099))) (node (node (node (lf 614411) (lf 8486367050803601473564) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 1035953265466703958) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 6125039685380314759180) (lf 119311307415701) (lf 119311307415701)) (lf 3359031)) (node (node (lf 1220629) (lf 1008900880974135340) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 138000520839194) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 7305766419586253045782) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 103914386137229) (lf 837769592020877366) (lf 103914386137229) (lf 103914386137229)) (node (lf 869298094524989600) (lf 138001460822078) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958125) (lf 7453250308979743342630) (lf 1958125) (lf 1958125)) (lf 102263909990452)) (node (node (lf 125905692565637) (lf 1035930175990972474) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 7010510420318724866056) (lf 13490512009) (lf 13490512009)) (node (lf 3449251) (lf 7969885260326791331908) (lf 3449251) (lf 3449251)) (lf 1035937872303685643))))) (node (node (node (node (node (lf 155653) (lf 1035944469373550603) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8486403099391829803072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 8781397851398063046664) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3211529) (lf 1071964470836527172) (lf 3211529) (lf 3211529))) (node (node (lf 1946263557) (lf 8412616103305648078876) (lf 1946263557) (lf 1946263557)) (node (lf 8707655931444491223180) (lf 1008926170412744794) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990909030104334484) (lf 720652913172807692) (lf 990909030104334484) (lf 990909030104334484)) (lf 3359035)) (node (node (lf 14295408787) (lf 8486484153190006341676) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 138002265882650) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504023779) (lf 972859989864153110) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 990895282853224588) (lf 837769593363054646) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 6644392003) (lf 1130534361642156102) (lf 6644392003) (lf 6644392003)) (node (lf 958547) (lf 855785095410728998) (lf 958547) (lf 958547)) (lf 9060401204))) (node (node (node (lf 1204363) (lf 1035947770391609434) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 8412724209487914467392) (lf 7046750245) (lf 7046750245)) (node (lf 182523896823820) (lf 7305766411889671651336) (lf 182523896823820) (lf 182523896823820)) (lf 3227925)) (node (node (lf 81605370723245044590002182) (lf 8486511165991677591580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1130500272620437512) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438565960) (lf 675621314945531924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162439)) (node (node (lf 10805764233) (lf 864793387331960884) (lf 10805764233) (lf 10805764233)) (node (lf 1414164371814563866) (lf 1130496975964553252) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1062975421309026468) (lf 108863999754266) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359103)) (node (node (lf 12819095703) (lf 8265096208204882935862) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 5903624711100845686792) (lf 117111478853827) (lf 117111478853827)) (node (lf 1126035161941164210) (lf 8781541983078813581350) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 100064618528822))) (node (node (node (lf 10000343173) (lf 774704903586414620) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 8412697192288196706376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843407) (lf 1071931485487693832) (lf 1843407) (lf 1843407)) (lf 3178785)) (node (node (lf 1187857) (lf 7822239236948668891180) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 137998105378828) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 7305658332095684329492) (lf 50033349713947) (lf 50033349713947)) (lf 3473749)) (node (node (lf 828750302433935496) (lf 1008916274136809524) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362592315) (lf 137999850209318) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 7305793446681575456800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870490002604060)) (node (node (lf 8265006124671624773776) (lf 1026920777712959542) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 8781325793804024987656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16510550200) (lf 972874283515314224) (lf 16510550200) (lf 16510550200)) (lf 981886982677020730))) (node (node (node (lf 1630343) (lf 819740899860201500) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 8486511196778003169364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 675616911664529420) (lf 14295916691) (lf 14295916691)) (lf 3457325)) (node (node (lf 1450129) (lf 8043681230626878980140) (lf 1450129) (lf 1450129)) (node (lf 1387172460461703188) (lf 138001058545686) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 794711) (lf 747680004065935382) (lf 794711) (lf 794711)) (lf 3391845)) (node (node (lf 18143888236557) (lf 1026940568519524404) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 1130534360165761072) (lf 175926223028272) (lf 175926223028272)) (node (lf 1941677) (lf 891813892295540772) (lf 1941677) (lf 1941677)) (lf 1008900880973791243)) (node (node (lf 1351717) (lf 981886979388653626) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 6125057697579801018376) (lf 57730333745223) (lf 57730333745223)) (node (lf 210014640652350) (lf 7305793463174249873470) (lf 210014640652350) (lf 210014640652350)) (lf 1026926274868150283)))) (node (node (node (node (lf 548883) (lf 123154362794070) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 8265096213702441074752) (lf 6912598055) (lf 6912598055)) (node (lf 58829979607107) (lf 765686710423339016) (lf 58829979607107) (lf 58829979607107)) (node (lf 3178765) (lf 8781623065464292442182) (lf 3178765) (lf 3178765))) (node (node (lf 6346382602072256233604) (lf 8486457122796149047324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8486529217773582450784) (lf 1433647) (lf 1433647)) (node (lf 5973401671) (lf 7453223273088327909388) (lf 5973401671) (lf 5973401671)) (lf 3506491)) (node (node (lf 1237015) (lf 8486529189186280128556) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1130493677161185312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 765699900402040858) (lf 15504007331) (lf 15504007331)) (lf 3506547)) (node (node (lf 2214846491) (lf 8043645207327418089526) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 138004682096744) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 972878685722574886) (lf 679987) (lf 679987)) (lf 123154631229492))) (node (node (node (lf 1597587) (lf 1026943867054456839) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 1026926275271098432) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (lf 3277079)) (node (node (lf 1433745) (lf 1035913683316555804) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1130514566271811592) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493385) (lf 855765297221812244) (lf 123709622493385) (lf 123709622493385)) (lf 3293511)) (node (node (lf 14563860617) (lf 1008908577555300404) (lf 14563860617) (lf 14563860617)) (node (lf 1126004373065261226) (lf 1130511269615927332) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 61029942616103) (lf 118754235842586) (lf 61029942616103) (lf 61029942616103)) (lf 3473791)) (node (node (lf 10625612834976808796176) (lf 1008906378532274230) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 7231790284410349322248) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023543) (lf 1071947978162110502) (lf 2023543) (lf 2023543)) (lf 1008906381149601846))) (node (node (node (lf 11074117765) (lf 8486276978811053899804) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1008916274808094792) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843345) (lf 6051198665889813790732) (lf 1843345) (lf 1843345)) (lf 3227943)) (node (node (lf 2214731785) (lf 7084387488397454164012) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 1130493676355878932) (lf 12953460881) (lf 12953460881)) (node (lf 137453719216338) (lf 7969786154746709934100) (lf 137453719216338) (lf 137453719216338)) (lf 3277145)) (node (node (lf 972878685320429704) (lf 116554004594740) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96111964126363120197550110) (lf 1130507971483648042) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870067985174806694) (lf 1071944679627227168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913683047514123)) (node (node (lf 2886000675) (lf 864793388808405050) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 101164196773896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3113076) (lf 104465953521726) (lf 3113076) (lf 3113076)) (lf 1035930178205564986))) (node (node (node (lf 13490004101) (lf 8043618171436002656284) (lf 13490004101) (lf 13490004101)) (node (lf 1351104630041640972) (lf 1008926169741606998) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 101164465209356) (lf 48933972254741) (lf 48933972254741)) (lf 3309873)) (node (node (lf 1812127763) (lf 954857684774584364) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1130514567211335702) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288929) (lf 828753600967917590) (lf 6510288929) (lf 6510288929)) (lf 3539301)) (node (node (lf 1279038238836817932) (lf 1035951066443415604) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 16845832296) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076833871) (lf 882795693897973796) (lf 61030076833871) (lf 61030076833871)) (lf 1035922479140667403)) (node (node (lf 3557138469) (lf 8265123232001670463546) (lf 3557138469) (lf 3557138469)) (node (lf 48933166948361) (lf 7305649318299359805448) (lf 48933166948361) (lf 48933166948361)) (node (lf 3227907) (lf 891817186803892286) (lf 3227907) (lf 3227907)) (lf 105560230330379)))) (node (node (node (node (lf 1138821) (lf 126450683002891) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 981890277923536960) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 792708308187611144) (lf 113263322349706) (lf 113263322349706)) (node (lf 3162383) (lf 1071975465952804952) (lf 3162383) (lf 3162383))) (node (node (lf 774704907278172292) (lf 1026906483659030556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 138004682154094) (lf 7449485359) (lf 7449485359)) (node (lf 5839151127) (lf 747674510937079820) (lf 5839151127) (lf 5839151127)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 900819985864507444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 101165808132128) (lf 12953526455) (lf 12953526455)) (node (lf 13134604255219359170596) (lf 855774093314916378) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3219847)) (node (node (lf 2080595991) (lf 864791191127326774) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 7453340380972290916390) (lf 2023635) (lf 2023635)) (lf 126453166161972))) (node (node (node (lf 1409359877) (lf 123152416636939) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667527847972) (lf 8412670170690432434248) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695947) (lf 882780300735184904) (lf 1695947) (lf 1695947)) (lf 3195163)) (node (node (lf 1695883) (lf 954857684640104492) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1130491476795719692) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 6125039689778361270292) (lf 14564368585) (lf 14564368585)) (lf 3260747)) (node (node (lf 14563942549) (lf 981890277923356724) (lf 14563942549) (lf 14563942549)) (node (lf 12685107373) (lf 1130534359360454692) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 6494001599448057430048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 819740897712504843)) (node (node (lf 106113677910173) (lf 8265123229802647207990) (lf 106113677910173) (lf 106113677910173)) (node (lf 954873085387358340) (lf 675614712641273864) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798679) (lf 891806191687614506) (lf 7986798679) (lf 7986798679)) (lf 1035927979182309430))) (node (node (node (lf 13221798021) (lf 954848888547082268) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 1008922871206690900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 828743704692031500) (lf 6107603027) (lf 6107603027)) (lf 3457321)) (node (node (lf 10805715085) (lf 8412553061706957799468) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 1130514567077117972) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 855765300040679444) (lf 14832853205) (lf 14832853205)) (lf 3473755)) (node (node (lf 50031738724379) (lf 1035944469373550644) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084410014100092207262) (lf 138000118644778) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047258185) (lf 747687705076613156) (lf 7047258185) (lf 7047258185)) (lf 94561490010123)) (node (node (lf 11476967587) (lf 8486367067296275890234) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 972852292208508936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941725) (lf 107764488405060) (lf 1941725) (lf 1941725)) (lf 954868679756480519))) (node (node (node (lf 106507) (lf 8043645193033766928412) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1026943867054456918) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 972854491231764492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3473717)) (node (node (lf 10134659219) (lf 8486457131592242069548) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 137999715434522) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272225) (lf 747680008495218710) (lf 15101272225) (lf 15101272225)) (lf 3457383)) (node (node (lf 121506840682645) (lf 126450951569460) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118384) (lf 909831586185822270) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911055) (lf 1071946878650482724) (lf 16040911055) (lf 16040911055)) (lf 100059182432267)) (node (node (lf 29140078338053) (lf 8486511182484352008250) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125765) (lf 6272640657369000624136) (lf 119310502125765) (lf 119310502125765)) (node (lf 3293443) (lf 972881980096708670) (lf 3293443) (lf 3293443)) (lf 1008916274136809483)))) (node (node (node (node (lf 1138823) (lf 1008926172627337306) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 105560230510656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5033730061) (lf 909828288926007304) (lf 5033730061) (lf 5033730061)) (lf 3293455)) (node (node (lf 647185) (lf 8412697168098940895260) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1130491476527284232) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 891789699013197836) (lf 53332287348821) (lf 53332287348821)) (lf 3473729)) (node (node (lf 10805764245) (lf 1008906378532012084) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 1130514567882424352) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 891803990382395418) (lf 125909316706469) (lf 125909316706469)) (lf 3441021)) (node (node (lf 253975) (lf 8486403093894271664182) (lf 253975) (lf 253975)) (node (lf 5704851525) (lf 7305541231908302716936) (lf 5704851525) (lf 5704851525)) (node (lf 2056371) (lf 882796793409601574) (lf 2056371) (lf 2056371)) (lf 864791188308672523))) (node (node (node (lf 2483134469) (lf 126450951569419) (lf 2483134469) (lf 2483134469)) (node (lf 25841543503907) (lf 1026930672914841672) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040714443) (lf 8781541966586139164680) (lf 16040714443) (lf 16040714443)) (lf 3440925)) (node (node (lf 1433759) (lf 1035922479140732972) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 1130500272888872972) (lf 4362477613) (lf 4362477613)) (node (lf 1843417) (lf 7969714097152671875092) (lf 1843417) (lf 1843417)) (lf 3457357)) (node (node (lf 12416458889) (lf 105560230330420) (lf 12416458889) (lf 12416458889)) (node (lf 12684992669) (lf 138001058676774) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526567) (lf 7010555469509138186272) (lf 131407143526567) (lf 131407143526567)) (lf 900805696709787676)) (node (node (lf 15100813469) (lf 8412724203990356328502) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276696404100) (lf 7305586267904576503816) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023607) (lf 7969849220534656024624) (lf 2023607) (lf 2023607)) (lf 102260353220619))) (node (node (node (lf 581639) (lf 85769020932124) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8265123246295321624660) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 7453151215494289850380) (lf 5839151171) (lf 5839151171)) (lf 3260715)) (node (node (lf 11879456905) (lf 8265006130714777223212) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1130493676490096662) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 7969885233938512265236) (lf 14832803997) (lf 14832803997)) (lf 3342687)) (node (node (lf 85232590957989897477251082) (lf 125351037157428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1130512369932877872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630363545429098538) (lf 7453277329477995986980) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 954857684640038923)) (node (node (lf 15235080355) (lf 8265042167208377647162) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 6493974564656153624584) (lf 1646665) (lf 1646665)) (node (lf 974959) (lf 1071965575314260038) (lf 974959) (lf 974959)) (lf 981890277923356683))) (node (node (node (lf 1155211) (lf 864776897476165660) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 125351439925334) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 6272613637970259607564) (lf 121510330671253) (lf 121510330671253)) (lf 3408183)) (node (node (lf 46732801187861) (lf 1026915279752052780) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 16845832218) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 7969849206241004863510) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 121506572181645) (lf 8043618185729653817398) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 1130534361105285182) (lf 1597507) (lf 1597507)) (node (lf 1958065) (lf 828759099599880230) (lf 1958065) (lf 1958065)) (lf 105557411659787)) (node (node (lf 94569074278532) (lf 7822320312737077985344) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 7305658325498614562824) (lf 119310502125705) (lf 119310502125705)) (node (lf 3514795) (lf 891820485338775620) (lf 3514795) (lf 3514795)) (lf 116557292945492))))) (node (node (node (node (node (lf 548869) (lf 119855827861590) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 900825485704495168) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 6494019600652427411464) (lf 1663051) (lf 1663051)) (node (lf 3227913) (lf 909835983359918150) (lf 3227913) (lf 3227913))) (node (node (lf 3020136461) (lf 8486403079600620503068) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486540) (lf 8486529214475047567450) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990910679573102740) (lf 6125057699778824273932) (lf 990910679573102740) (lf 990910679573102740)) (lf 3391803)) (node (node (lf 14295474325) (lf 981879283881033772) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 138003205521434) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 8781623039076013375510) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 990895282651824268) (lf 7379562420672666271798) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13356277955) (lf 138002266128458) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899)) (lf 5771788299))) (node (node (node (lf 1335435) (lf 119853881704455) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 8486511185782886891584) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 7453340364479616499720) (lf 1695823) (lf 1695823)) (lf 3162391)) (node (node (lf 1187979) (lf 1008892085552283676) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 138001058430984) (lf 12819243183) (lf 12819243183)) (node (lf 12691792317210438565960) (lf 738671705165348884) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211591)) (node (node (lf 12416458903) (lf 900822184887795764) (lf 12416458903) (lf 12416458903)) (node (lf 1414162721943142426) (lf 1130500274499485732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 129757741613220) (lf 111063023042586) (lf 129757741613220) (lf 129757741613220)) (lf 3383707)) (node (node (lf 104464343359638) (lf 8412670160794827784246) (lf 104464343359638) (lf 104464343359638)) (node (lf 125907571876035) (lf 6124985639985762959368) (lf 125907571876035) (lf 125907571876035)) (node (lf 958565) (lf 909818391173873702) (lf 958565) (lf 958565)) (lf 100064886964278))) (node (node (node (lf 11074084997) (lf 8043555121041219354652) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 8486484168583169130568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843401) (lf 5534689831825006821388) (lf 1843401) (lf 1843401)) (lf 3211553)) (node (node (lf 1140957193) (lf 8043600165833586163756) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1130534357749841932) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 7969741118750436147220) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490133)) (node (node (lf 972865490509791368) (lf 1026930672914726964) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592311) (lf 1130534359494672422) (lf 4362592311) (lf 4362592311)) (node (lf 1071983720075411622) (lf 882793494874718240) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1008892084880637963)) (node (node (lf 1335331) (lf 1035927976967716918) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 720650709317664776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1769656) (lf 1071953475720249392) (lf 1769656) (lf 1769656)) (lf 1026922976333217803))) (node (node (node (lf 1122313) (lf 8043600157037493141532) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 1008922871877861460) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 738667307118837772) (lf 14698569923) (lf 14698569923)) (lf 3506477)) (node (node (lf 1204243) (lf 8412616112101741101100) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1130507970141470742) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 745559) (lf 855766396733440022) (lf 745559) (lf 745559)) (lf 3424613)) (node (node (lf 15944730714125) (lf 1035947767908483124) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 138001461477438) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676909) (lf 101166076461092) (lf 15906676909) (lf 15906676909)) (lf 1026915279751708683)) (node (node (lf 3557072931) (lf 1008908577555529786) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964745) (lf 6493992579054663139336) (lf 48933166964745) (lf 48933166964745)) (node (lf 3187075) (lf 7969876249829001691198) (lf 3187075) (lf 3187075)) (lf 1026926277485690944)))) (node (node (node (node (lf 548899) (lf 123151745466379) (lf 548899) (lf 548899)) (node (lf 6912663591) (lf 8412670166292385923136) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 828759097586614280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3195149) (lf 1071965570348154950) (lf 3195149) (lf 3195149))) (node (node (lf 702640716170477700) (lf 954848890023739420) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1026943867457142880) (lf 3288719403) (lf 3288719403)) (node (lf 5973401623) (lf 738667311682322444) (lf 5973401623) (lf 5973401623)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 1026915280154820652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 1130494776672829472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 855771894291628058) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 2214846487) (lf 8265006136212335362102) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 5460866824533992112136) (lf 13624729795) (lf 13624729795)) (node (lf 13651122103079349665842) (lf 101166210678822) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125351036878859))) (node (node (node (lf 1597603) (lf 1026943867054456843) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 1035933474525855808) (lf 7046832165) (lf 7046832165)) (node (lf 647239) (lf 7305793433487435923464) (lf 647239) (lf 647239)) (lf 3293463)) (node (node (lf 1695889) (lf 819749693805723692) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1130534357481406472) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 891794094777647124) (lf 15101272277) (lf 15101272277)) (lf 3342663)) (node (node (lf 14564139159) (lf 900825483422728244) (lf 14564139159) (lf 14564139159)) (node (lf 1126003273486450858) (lf 1130512369127571492) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 57731273252903) (lf 6125057710773940551712) (lf 57731273252903) (lf 57731273252903)) (lf 3539327)) (node (node (lf 10625756950164884652048) (lf 1026920777310191670) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 7305577260705321746440) (lf 125907571875973) (lf 125907571875973)) (node (lf 974951) (lf 855785095679164458) (lf 974951) (lf 974951)) (lf 1008906378532012043))) (node (node (node (lf 13221601413) (lf 774704904928591900) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 8486529204579442917448) (lf 102815948431523) (lf 102815948431523)) (node (lf 123159128375440) (lf 6124985642184786214924) (lf 123159128375440) (lf 123159128375440)) (lf 3260711)) (node (node (lf 3288473609) (lf 7379535393577343860780) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1130494775867523092) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 137453719216330) (lf 792714905257377812) (lf 137453719216330) (lf 137453719216330)) (lf 3342681)) (node (node (lf 972878685320413320) (lf 981901273039798324) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405495) (lf 1130511270018580522) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731273498697) (lf 6494001601647080685604) (lf 57731273498697) (lf 57731273498697)) (lf 1035913685531148316)) (node (node (lf 3422904355) (lf 8043645209526441345082) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 855758700152045576) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056429) (lf 1071961177267748926) (lf 2056429) (lf 2056429)) (lf 102261695397899))) (node (node (node (lf 13490069641) (lf 8264979100320919928860) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510409228) (lf 1026940568519524438) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544308436063486623812) (lf 855760899175301132) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3375413)) (node (node (lf 5570224147) (lf 8043735273822407524396) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 137998776467478) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769312) (lf 7010510428015306260502) (lf 193520556769312) (lf 193520556769312)) (lf 3359079)) (node (node (lf 1279039888305586188) (lf 123152416636980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 138004682702958) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960495) (lf 891802893152731172) (lf 7449960495) (lf 7449960495)) (lf 1035922481624170540)) (node (node (lf 6778363941) (lf 8486484160886587736122) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 7453223270889304653832) (lf 57729259970569) (lf 57729259970569)) (node (lf 3252619) (lf 8781541996272953114686) (lf 3252619) (lf 3252619)) (lf 109960223178824)))) (node (node (node (node (lf 1204357) (lf 126453166162006) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1008911876090413120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119860593516682) (lf 8781442887394336833544) (lf 119860593516682) (lf 119860593516682)) (lf 3211535)) (node (node (lf 139275) (lf 1035913683047989276) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 1130480481410842632) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 792710507210866700) (lf 47834326425623) (lf 47834326425623)) (lf 3375425)) (node (node (lf 10671546515) (lf 954863182198259764) (lf 10671546515) (lf 10671546515)) (node (lf 1515703) (lf 138001058627616) (lf 1515703) (lf 1515703)) (node (lf 107598678058756990325784612) (lf 765703198936973338) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375485)) (node (node (lf 4228112411) (lf 900819986804178998) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 6051162634893771505672) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 7969849215037097885734) (lf 2023603) (lf 2023603)) (lf 7113965579))) (node (node (node (lf 2483101701) (lf 1035953265466703883) (lf 2483101701) (lf 2483101701)) (node (lf 1333122666856742920) (lf 8486457146985404858440) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1695943) (lf 7453376393276635529224) (lf 1695943) (lf 1695943)) (lf 3244315)) (node (node (lf 1302663) (lf 981879282806980652) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1130493675819008012) (lf 1450033) (lf 1450033)) (node (lf 1777877) (lf 6272613642368306118676) (lf 1777877) (lf 1777877)) (lf 3293515)) (node (node (lf 12416360585) (lf 1008911876090232884) (lf 12416360585) (lf 12416360585)) (node (lf 12685107357) (lf 1130496976098770982) (lf 12685107357) (lf 12685107357)) (node (lf 108203214782563847118798886) (lf 828753601639006240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 819740903416971292)) (node (node (lf 123705863954589) (lf 8412697182392592056374) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026930679425286276) (lf 6272568599774962565128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798647) (lf 891813893100847152) (lf 7986798647) (lf 7986798647)) (lf 100064887128118))) (node (node (node (lf 73735) (lf 85767678754844) (lf 73735) (lf 73735)) (node (lf 837765199746654346) (lf 1026937269984608340) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5704933443) (lf 7010429357724455305228) (lf 5704933443) (lf 5704933443)) (lf 3522857)) (node (node (lf 11879456909) (lf 7822284272944942678060) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1130534358286712852) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 7305793440084505690132) (lf 14832853149) (lf 14832853149)) (lf 3490139)) (node (node (lf 50031738707987) (lf 116555346772020) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299327662) (lf 1130534359763107882) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61030076604459) (lf 8781397866791225835556) (lf 61030076604459) (lf 61030076604459)) (lf 819749693805658123)) (node (node (lf 12013838499) (lf 864793390150582330) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 74773770223624) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941693) (lf 909835988728627270) (lf 1941693) (lf 1941693)) (lf 954868679756480523))) (node (node (node (lf 221195) (lf 8265006121918684200988) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 1035951066443415638) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 1071933684510310412) (lf 119311307530437) (lf 119311307530437)) (lf 3506485)) (node (node (lf 14161207443) (lf 954857686116761644) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 137999849668634) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709823844512) (lf 7305703369191469744150) (lf 123709823844512) (lf 123709823844512)) (lf 3539303)) (node (node (lf 103914654638221) (lf 7379535399074901999670) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 1130514569895690302) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911023) (lf 828755801064947750) (lf 16040911023) (lf 16040911023)) (lf 100064886702132)) (node (node (lf 55528894341157) (lf 1008908578226700346) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 6494001586253917896712) (lf 110514274869385) (lf 110514274869385)) (node (lf 3318163) (lf 8781623061066245931070) (lf 3318163) (lf 3318163)) (lf 1026930675263766600)))) (node (node (node (node (lf 1204359) (lf 1026940568519524363) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 8265123235300205346880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 22280749124) (lf 972878683709308936) (lf 22280749124) (lf 22280749124)) (lf 3326223)) (node (node (lf 253963) (lf 8486484144393913319452) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 1130493675550572552) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 972854492306014220) (lf 48934106603593) (lf 48934106603593)) (lf 3506497)) (node (node (lf 10134659209) (lf 1026920777309929524) (lf 10134659209) (lf 10134659209)) (node (lf 32439015923739) (lf 137999447556128) (lf 32439015923739) (lf 32439015923739)) (node (lf 129757741859012) (lf 909818389160312858) (lf 129757741859012) (lf 129757741859012)) (lf 3473789)) (node (node (lf 516127) (lf 900819988146356278) (lf 516127) (lf 516127)) (node (lf 6778593349) (lf 7969624018563054534664) (lf 6778593349) (lf 6778593349)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795)) (lf 900819990092513334))) (node (node (node (lf 2483200005) (lf 126453166194790) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 1035937872303800392) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 909801898499457032) (lf 16040714439) (lf 16040714439)) (lf 3473693)) (node (node (lf 1695903) (lf 94565113954348) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 138001058463756) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777865) (lf 738671709728833556) (lf 1777865) (lf 1777865)) (lf 3490125)) (node (node (lf 14563942537) (lf 954873077803057204) (lf 14563942537) (lf 14563942537)) (node (lf 864795044787617948) (lf 1130507971215212582) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 135805726941351) (lf 792721502327144480) (lf 135805726941351) (lf 135805726941351)) (lf 85770967367708)) (node (node (lf 123708011454621) (lf 8486511180285328752694) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 7453160220494521352200) (lf 1630279) (lf 1630279)) (node (lf 16577781943) (lf 855780693203468336) (lf 16577781943) (lf 16577781943)) (lf 102263910219834))) (node (node (node (lf 1122439) (lf 6863008536317934354460) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 8412697198885266473044) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 7969660049559096819724) (lf 6107586627) (lf 6107586627)) (lf 3309867)) (node (node (lf 1187977) (lf 8412580083304722071596) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 1130494776001740822) (lf 12550824099) (lf 12550824099)) (node (lf 1008927827197329564) (lf 891794097059708948) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490145)) (node (node (lf 85232590957989897410068490) (lf 126450683002932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 1130514568956166192) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1630363545428901930) (lf 792723701350400036) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94563771711499)) (node (node (lf 12013887651) (lf 8412616119798322495546) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 7231844327605877866504) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864191) (lf 111063023288394) (lf 7986864191) (lf 7986864191)) (lf 981890281211904064))) (node (node (node (lf 1400971) (lf 7822320292945868685340) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 126450951569494) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217476) (lf 7010483400919983849484) (lf 990910679573217476) (lf 990910679573217476)) (lf 3424567)) (node (node (lf 10182836931262867980292) (lf 1035922479141011500) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 138001460477978) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 855766399552307222) (lf 7181492323) (lf 7181492323)) (lf 3457387)) (node (node (lf 846764701413179532) (lf 8264979114614571089974) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 1130534361507938372) (lf 4765294659) (lf 4765294659)) (node (lf 1941681) (lf 7010555472807673069606) (lf 1941681) (lf 1941681)) (lf 109960223064116)) (node (node (lf 125355869642914) (lf 900825484362317888) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270277) (lf 7453232278088559411208) (lf 14564270277) (lf 14564270277)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567)) (lf 116554004594699))))) (node (node (node (node (node (lf 548875) (lf 119852807929867) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 954868679890862144) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 7010528434717234380808) (lf 7181295691) (lf 7181295691)) (node (lf 3260681) (lf 8781560015069509140550) (lf 3260681) (lf 3260681))) (node (node (lf 80999653353768227677749252) (lf 954848888681562140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1026940568922259546) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106587207) (lf 6272631652368769122316) (lf 48934106587207) (lf 48934106587207)) (lf 3440955)) (node (node (lf 14295408773) (lf 8412724198492798189612) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 16845176858) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 738678302235164698) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 8117414157133615890572) (lf 7822284278442500816950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1130534361910591562) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091)) (lf 119852807651339))) (node (node (node (lf 1597579) (lf 119853881704459) (lf 1597579) (lf 1597579)) (node (lf 7046832167) (lf 1008911876761583680) (lf 7046832167) (lf 7046832167)) (node (lf 5302214727) (lf 7969849198544423469064) (lf 5302214727) (lf 5302214727)) (lf 3211543)) (node (node (lf 1187975) (lf 8486529180390187106332) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1130507969201946632) (lf 16040468655) (lf 16040468655)) (node (lf 1549287205854937160) (lf 747678904554307604) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3227975)) (node (node (lf 14563942551) (lf 954865381221548084) (lf 14563942551) (lf 14563942551)) (node (lf 9224227824150620029098) (lf 138001058660388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 909831583300042778) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 1318945) (lf 8486457137089800208438) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 6493920521460625080328) (lf 125908377182403) (lf 125908377182403)) (node (lf 958549) (lf 8781559997477323096102) (lf 958549) (lf 958549)) (lf 981884783653765174))) (node (node (node (lf 13221568645) (lf 8264916049926136627228) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 8412724213885960978504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 666609712409772044) (lf 15101141137) (lf 15101141137)) (lf 3244321)) (node (node (lf 2214731789) (lf 8412535047308448284716) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 137998641610772) (lf 12953460909) (lf 12953460909)) (node (lf 121510733439179) (lf 747678908983590932) (lf 121510733439179) (lf 121510733439179)) (lf 3539285)) (node (node (lf 972878685320429716) (lf 1035937872303685684) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4228341815) (lf 1130500274902138922) (lf 4228341815) (lf 4228341815)) (node (lf 1108012517094375590) (lf 891800694129475616) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026906483658555403)) (node (node (lf 2617548835) (lf 7379562422871689527354) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 765686706262458376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056411) (lf 882809992917844030) (lf 2056411) (lf 2056411)) (lf 1026922978950807610))) (node (node (node (lf 4899086345) (lf 8412535038512355262492) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458404) (lf 8486529211176512684116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 747674506507796492) (lf 14698569875) (lf 14698569875)) (lf 3522861)) (node (node (lf 1543675923) (lf 8486403088396713525292) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 1130511268676403222) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12913153246644708950046) (lf 720658410730946582) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3457381)) (node (node (lf 18143888187405) (lf 119853881704500) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 138001998348358) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 7453340379872779288612) (lf 1957999) (lf 1957999)) (lf 1026915282369413164)) (node (node (lf 29140078338083) (lf 1035930175722405946) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 828752500516749320) (lf 57729259986953) (lf 57729259986953)) (node (lf 3195139) (lf 882809987549134910) (lf 3195139) (lf 3195139)) (lf 1035933474257109003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8486457142587358347328) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416439491) (lf 7010555456314998652936) (lf 120410416439491) (lf 120410416439491)) (node (lf 3244301) (lf 972888577166475338) (lf 3244301) (lf 3244301))) (node (node (lf 774698310208405636) (lf 981870486714236956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 138000521404464) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 6494001588452941152268) (lf 48934106488855) (lf 48934106488855)) (lf 3244351)) (node (node (lf 10256777031044682629126) (lf 837769590141796404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 1130496975696117792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 891800691847462938) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 4228128799) (lf 8412580088802280210486) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 5534653800828964536328) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 1071957877524906022) (lf 2056439) (lf 2056439)) (lf 125353654517812))) (node (node (node (lf 7158066364012550996100) (lf 1035951068658057312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 954873077937373256) (lf 7046733833) (lf 7046733833)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (lf 3326231)) (node (node (lf 1302667) (lf 837764092583641132) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1130484879725854732) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 972858889278275604) (lf 15101272277) (lf 15101272277)) (lf 3195211)) (node (node (lf 10805747849) (lf 954868679756480564) (lf 10805747849) (lf 10805747849)) (node (lf 1126004372998078634) (lf 1130514568150859812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029808365607) (lf 7453223284083444187168) (lf 61029808365607) (lf 61029808365607)) (lf 774704900767711243)) (node (node (lf 10625756967207516225552) (lf 1035927976699150390) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 7969660047360073564168) (lf 125908377182341) (lf 125908377182341)) (node (lf 974935) (lf 7969849217236121141290) (lf 974935) (lf 974935)) (lf 1008906381418037302))) (node (node (node (lf 11074183301) (lf 837755296490618908) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649251) (lf 1026930673317609544) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 3309863)) (node (node (lf 3288604689) (lf 8043618180232095678508) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1130500273425743892) (lf 1466419) (lf 1466419)) (node (lf 137453652033738) (lf 891813891221798932) (lf 137453652033738) (lf 137453652033738)) (lf 3359067)) (node (node (lf 32437539397651) (lf 1008922871206674484) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 1130512369530224682) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047274597) (lf 828753601907441700) (lf 7047274597) (lf 7047274597)) (lf 85769020735499)) (node (node (lf 6644129827) (lf 8265006138411358617658) (lf 6644129827) (lf 6644129827)) (node (lf 127007486189767) (lf 891787497707880456) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056413) (lf 891820490707484740) (lf 2056413) (lf 2056413)) (lf 102263910383674))) (node (node (node (lf 900799099506311300) (lf 837755299711893532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1035947767908483158) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623764) (lf 891789696731136012) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3391797)) (node (node (lf 3422773267) (lf 8265096202707324796972) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 1130534358420930582) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305049) (lf 7305658333195195957270) (lf 15101305049) (lf 15101305049)) (lf 3408231)) (node (node (lf 88521223348365) (lf 1035953265466703924) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 1130511271360757822) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927759) (lf 909817291662245924) (lf 7449927759) (lf 7449927759)) (lf 94565113888779)) (node (node (lf 3557072901) (lf 981886980462428218) (lf 3557072901) (lf 3557072901)) (node (lf 57730333745161) (lf 738665112659066888) (lf 57730333745161) (lf 57730333745161)) (node (lf 3260675) (lf 7969903271426765963326) (lf 3260675) (lf 3260675)) (lf 109960491614280)))) (node (node (node (node (lf 1335429) (lf 7114244107) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1026926274868330560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860392116362) (lf 882806691161735176) (lf 119860392116362) (lf 119860392116362)) (lf 3244303)) (node (node (lf 253969) (lf 85769021210652) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1130485978969063432) (lf 4228243499) (lf 4228243499)) (node (lf 5839052823) (lf 101164465848332) (lf 5839052823) (lf 5839052823)) (lf 3408193)) (node (node (lf 12282224791) (lf 100061329932340) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 1130507970812559392) (lf 1581241) (lf 1581241)) (node (lf 13134604253569890156580) (lf 101166210138138) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391869)) (node (node (lf 253979) (lf 8265042165009354391606) (lf 253979) (lf 253979)) (node (lf 8338874188302428700867) (lf 6124949611188743929864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056419) (lf 855775195645329446) (lf 2056419) (lf 2056419)) (lf 837769590141796363))) (node (node (node (lf 4630585349) (lf 1035953267949748324) (lf 4630585349) (lf 4630585349)) (node (lf 1333122667527831560) (lf 981894675970048072) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1958095) (lf 7969885227341442498568) (lf 1958095) (lf 1958095)) (lf 3277083)) (node (node (lf 1433735) (lf 1008900880973856812) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 1130494775330652172) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272265) (lf 7010483405318030360596) (lf 15101272265) (lf 15101272265)) (lf 3342667)) (node (node (lf 14563844233) (lf 1026926274868150324) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 1130500274633703462) (lf 12953559213) (lf 12953559213)) (node (lf 108203214755541699262988326) (lf 7010510433512864399392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 837755296490422283)) (node (node (lf 12953329823) (lf 8486484158687564480566) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 7010438362724686807048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986667575) (lf 972878686393663536) (lf 7986667575) (lf 7986667575)) (lf 864793387331960843))) (node (node (node (lf 188423) (lf 1008892084880834588) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 1035944469373567060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933395) (lf 7231790286609372577804) (lf 5704933395) (lf 5704933395)) (lf 3162411)) (node (node (lf 1187981) (lf 864785692227010604) (lf 1187981) (lf 1187981)) (node (lf 12550856883) (lf 137998775828502) (lf 12550856883) (lf 12550856883)) (node (lf 15101305045) (lf 7969876226739257507860) (lf 15101305045) (lf 15101305045)) (lf 3211615)) (node (node (lf 85231410240267290920763402) (lf 119852807929908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 138001058758704) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 58830516477995) (lf 7453250307880231714852) (lf 58830516477995) (lf 58830516477995)) (lf 819749699509993516)) (node (node (lf 11476983971) (lf 900822185827434554) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 6051252706886319079432) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1810621) (lf 972886383511928902) (lf 1810621) (lf 1810621)) (lf 105562176667712))) (node (node (node (lf 352267) (lf 8412580074508629049372) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 123152416637014) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 6051252709085342334988) (lf 121510599237829) (lf 121510599237829)) (lf 3522869)) (node (node (lf 945853788350218387) (lf 981879282807259180) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015777091751) (lf 138000118136858) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 101165136936982) (lf 1859683) (lf 1859683)) (lf 3359083)) (node (node (lf 121506840682637) (lf 7822257256844736544822) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305052832) (lf 1130522266477199422) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407076245678) (lf 7010528451209908797478) (lf 131407076245678) (lf 131407076245678)) (lf 102258474123275)) (node (node (lf 125905692565667) (lf 1026922976736215098) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 828753600028393480) (lf 14564270279) (lf 14564270279)) (node (lf 3350935) (lf 1071961172301643838) (lf 3350935) (lf 3350935)) (lf 1035937874518523976)))) (node (node (node (node (lf 1335431) (lf 1035947770123173978) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 8412697187890150195264) (lf 3288653861) (lf 3288653861)) (node (lf 182523896823820) (lf 101164197412872) (lf 182523896823820) (lf 182523896823820)) (lf 3178773)) (node (node (lf 385035) (lf 981870487788011548) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1130494775062216712) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348809) (lf 1071933684510949388) (lf 53332287348809) (lf 53332287348809)) (lf 3522881)) (node (node (lf 12416376981) (lf 1035927976698888244) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629418) (lf 1130534359092019232) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129757741858980) (lf 909820588183601178) (lf 129757741858980) (lf 129757741858980)) (lf 3506557)) (node (node (lf 10805829783) (lf 954863182332723254) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 630578721601978376) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763)) (lf 954863182198259723))) (node (node (node (lf 4630683653) (lf 774704901304713244) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 109958277021768) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190345) (lf 972852293282758664) (lf 15101190345) (lf 15101190345)) (lf 3490077)) (node (node (lf 1695919) (lf 6863008545114027376684) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 1130507969470382092) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 6494001592850987663380) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 14564139169) (lf 109956934729780) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 101165808025632) (lf 131407143297191) (lf 131407143297191)) (lf 85767678558219)) (node (node (lf 12953329809) (lf 1008906379203444790) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 7969669054559328321544) (lf 56630687899719) (lf 56630687899719)) (node (lf 2015448) (lf 7969885249331675054128) (lf 2015448) (lf 2015448)) (lf 981886982408585274))) (node (node (node (lf 1237127) (lf 7084369465202851627036) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8486484175180238897236) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 666609717644263436) (lf 14698586323) (lf 14698586323)) (lf 3391789)) (node (node (lf 11879587985) (lf 7822320301741961707564) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1130496975025029142) (lf 12550824083) (lf 12550824083)) (node (lf 6510305367) (lf 972858890352525332) (lf 6510305367) (lf 6510305367)) (lf 3514795)) (node (node (lf 1286173) (lf 7114244148) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1130522265537675312) (lf 1581121) (lf 1581121)) (node (lf 1630361895557480490) (lf 8781442902787499622436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567328825388)) (node (node (lf 15235113123) (lf 8265096210403906191418) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 7305631303900850290696) (lf 57729259987013) (lf 57729259987013)) (node (lf 974911) (lf 118759604682840) (lf 974911) (lf 974911)) (lf 1008911878707740736))) (node (node (node (lf 1663115) (lf 900805693153017884) (lf 1663115) (lf 1663115)) (node (lf 6936768500368374268044) (lf 8412724223781565628506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990910679573217428) (lf 7305631306099873546252) (lf 990910679573217428) (lf 990910679573217428)) (lf 3473719)) (node (node (lf 10182981046450943836164) (lf 94565114232876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 138001863180314) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459523) (lf 891795196571336726) (lf 7181459523) (lf 7181459523)) (lf 3506539)) (node (node (lf 990879889489035404) (lf 8412553067204515938358) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 1130514570432561222) (lf 5033746499) (lf 5033746499)) (node (lf 15973843120) (lf 7305703377987562766374) (lf 15973843120) (lf 15973843120)) (lf 109955995041803)) (node (node (lf 1026915284114751620) (lf 8265042170506912530496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 7969741112153366380552) (lf 13490495625) (lf 13490495625)) (node (lf 3383707) (lf 909834883848290372) (lf 3383707) (lf 3383707)) (lf 981901273039798283))))))
set_option maxRecDepth 524288 in
private def p26122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c3214e858b920da417b8354908f0b145998b4504462e2a2f8c5f10c560432162cead06ae09cc13b8b5516c601dc14682c50312068c0d08aef16122c7c74b8057019e028c742884716892b561af82e906a9211e0678225155a2db456a8ebc858b3ab4423815f00960b14754c07b01192b5609d8135163e058456a4e8580c20abc0e88e850429211e756835704ee2d8c7548aad108e08947428b449d63064c0864847908e2c7c2e48eb106a93aa64238b1f02762db2423cead06ae09dc5b18847019e3b1c1578b4500b23b2c5568ed105d22db417c814115de2e24754810d0c4a179432184eb03593b4676382af168a0164756835704ee2d8c067884704e62d5414680770b920d541af81ab0c8617943098e9701453b2e75683571d8e0abc5a28277044a2d8a763c1a71d5a0d5c13b85d10b920d741ac831106f13ab676380af1d593b1e56283571d723b0c58f80c7054a01cc7658b551d8e3ab405a81a315de2c240b180eb00ae3a5c4238ebd01460a545a2821505d2043431286270bca17a43218633035a13840ac4ead86ae3ae415285c91d593b1e1ab8eb9054a17247638ead9d5a0d62763cac506ae3ae47618b1f1612058c7658b550ba2173414381d1168a0a5402c802d018e211c03985c7017a068c20c8aef170e3a5c07584c11d8d3b3e38986329d972b141ab8eb91d862c7c0638847054a01cc12d85c90b8e09bc12c8b33005a00ec5848163010e182c2f286311d960d6405e81a308322bbc5c380eb1d9b13040ac4ecb86ae3ab475cc5d10b9a1724142828900fa0aac76442c586ae17442e685c9014a02a40558359058a3ae414282891d93074c12c4eb986ae172405480ab06b20b145b18e910ba2034c06883791d722ab2351c7110d453b1e0ac80a30c663b1638986149d8706842e482a506da0d621abc35716d93b0632181ac9d7b03ac02b8ebc9d3f06ac0518e9f0c853a6e74d816300f62b12759c35d054a0de2749c59b0b1e017c030830b1d250d5e2e48eb31d6e0d5c5b1836906b23aee05482cc9d6f17240d0836b06b10d5e7558b5506ae0974599825f158a012c03d8eb3163e3adc5568ebb02be022c75c8e909d7701540678847051a01dc75d81a315de2c2474b8ebf81d6028c75ec6130c2a185c2f285e90bda190c3198629035a056426f810e9d7717241ae8eb985ee08945a24eb7809601ec2e885cf01a2022c09a81809d6702ac0588eab16aa0d5c1528b6304ba2ccc12f8ac50096022c1578b451d66089409a8aac9d6b18ac380864c9d6717442e78181027608945564ea78c4a1c443004e9d8e2618821abcea716da0da45b18e9d06ae17240fe8b33043e2d1475982f706b93a9e74e85c91d660d6274ecea71d393ace1ab82af054a2d145b1821f03fa2cca74ec5c70ec202a40d181a115de3a745c38e4b1706125c47b4eb186d62db2757c7250e093ab61b48b6c9d571724102c07d04093aa60758b088c9f17d43274ea78b8e02bc05e8b091d4713047514ea58e4e1be638c86f89d4710545c34205855609520fec1fd002e0812750c5c905f20dac1aa484783162c221abc3571d26211a74fc7110c253a765848b1f1d3617442e785c7098221140c181810092023a74dc15f02c2058c56a8ac51d3301240454e978b8e10b42148e959706392c5c34e938b9202d405b835c908f173442382a50afd211e1ab85c906aa0d740d08847155a2db41b48b63044a08ac5a288e31665211e5b68b1f161217442e78141026a2e2427a8ad5030213ac0b088469d231724747c0a901560d72474c061055e238e0e8821487a70de41ac43579d0e17342e385970a3e14741e983fd0822238c1ab88e887a7014c7478b8b0b2e163c1f38b8307a63a142a14e8f9c4e2ab2746c063070a0f52745c0191d1300b40fd4723808e389a2ffc5e30e4617fc38ac7150b953a1e2c785be9d0b0bdc5b6435788122e1a1aac35701760d52340c4370aed17f62fe86809cdb39b434141db83b2076c2d14e83862e1702740c4b10b7d19be38c866e9cff03840e14e7d8b7639ee18a85c09cf316ec73bc3150b8539d62dd83130b8517ee36e85fb0d3a0d92739c5ff0d2939c634a86798e4a19e2338c4bd0b7d17e633883650bf21a62737c7231cdb1c943364e6b85c638e62e58e390ce139a6168820d05dd1c26384858c9ccf18ec360c70f0d81399636a86df0d151afe35f86cf8e4a1b3a731c5c906520cac16e82529cc31c3c3384e5f8672176272ec2a904a5396e2c88e59895a16fa72bc51d0ba611f272ac5b1068a0bba729c5a7093a11442364e51802a00ac1d94e4f83aa074c7244e4d8652392403e81d30556094a725c07f08720e3420c432d8b920ccc1964e498b920cb2723c3370bb1391603183d09c871aa4720c7010c5538fe05980b9005d38f62d285191c77172c3728e398e1e1c6a71bc06308720f4271ac0630b7e16e41ec4e33814e02d40e14e31896e1712717c0bb038538b602e80db00dd38ae27885d89c531304555441180fe0e1c20843d3886a018c1f8838507a5389e02e80dd07fe01ba712c05d086a0fe41e9441188661042711c43507f20f42710c5cb06c61c5c38c86969c3f1c9438a46e38e321b8a70ec2671c37172c33187030e39386620484c4888f10fc22380c09c2f1c9439144638b3a164c2a3854105620852230c46108c600ba70ac20d0465) (q (ReplayFast.packedGroup 6 0x284449d42c181f22b2457880cf0d062bec174812d02822b5c78a8a9900ae3c4c11582250c4a2bcc57a871100960bdc0e8866915fa07ec148836104b60b02508c0fb14213cae03d80d504ee022a793c1d705520962783caf5044a2be22f9c65d001e1b642f949e9854608524dcc6730ca71c0c32946838d0627a41a389b89ce70a8c47146838d0627a62e385c913d227ba543c5c906d20d524f4c4e513d11a0e34189b98b8e3c9c4dc46959362138c4df46838d2a172416a868303c62a1c1aa8a911e0e24ea543c31715f5259e275848d09ea29da1b5c36b166d1a0e16a89670b520c8434187250cda0b840f885970b9a147c2e38a8709ca29ea4b3c5c712ce13944af46958b920d7c1aa869505aa0c84343870f0cfa39cc72a8f29844e2de2793c4e513613c9615a85670afd1a562e4835f06aa2a4449082d306421a0c392866d0d2a0b841b1822d16f13c8e2d482d305c53c8620c8b749d7309645a548d986be172475c88d89e3f2bd457e859b0b1e172456b830f05da260c75cc3470686264a5b5cb6b064139ce3af8b6b86c639cc34148d9868a260a46bc2d305c110ae5ba842b16f51d867898ad68ebf0b541a383208c43188438986028d032bdc2aa8b0281b30ad406c83cd1e322cec1138b6a857f38a454c40d98b920acc15f83591e323a4c34085d1056a0de430d857301b2171c060876109ca1d7a15fc2b31e323aac15a85d10b9202f40c481a3034215dc48283791d7214fc1aa82e911ae2d9c21682b9057e2b8c57d849701d63c3246bc5c711b2139446b4f1d886e0302787c42d08523c3a774c0d11dd13c6e1188b06958708c45614e99815202bc74c4ac995923c6c557816115613c6e0b38163158d2b265648af102ca2aca78bc5a91e2d3c662e48317062a0d5278bc2d31e0d3c5677c8ad703162b62789c10d01d6039c5634f0b80b2186432680a30ade0842762c24301463b1432c4ea18b8e2d447258b4e9d3f087c1128a9c959b191c302c70d0c0917962e38aab1c962aa21b5c2c505260f342e48f110bca17b41b582f91d422bd41aa8b0d06be062c094811f153e2b3402a81611d3d0dae1e685ed0bca2b740cd836a8bdb01d457a45e5819e3c2c586436b879a2b747848057058a3c4414985c90146184c30b85e50bda190c3148f13161a0dac1aa82e902193c4e78480570b92043408782e906aa0d7c27181ae9e23171c215842f1e1f2d047258b3e9e1b015c0518ed102253c2e066813b153d3c260758af49e0f0b8473683209e0b1c943414b818a5614c45c04f03817a0d72780c5c71dff01fc20a4efd819e033454d4efb80f6023a77cc18d03262bc277bc5cd0afd3bd62468a709de717242cd858f03423adc185835c9de32d042988b7e8c1b1c4c3064eef8b8e2bd458185311c962c0270fc58d0b96387c3824eaf8b1a3abc3704eed81ae022e025808a9dd71c4c32c4ee980f601040454ee78ba2173c0918ee5823a0602771c5d10b9e010402181849dab10cc76a4ee1885610bc5bf45f78d5a028c2fb861c9dbf185c0514edb8e1a1a9a76bc05900b62cfa76ac07b1da7171c20a4eb98ba217242cd858f06160de41aa4b2386fe125c1e54ab58b8e10ac217884596ba392c5ad43d38aaa0dfc260840c879b0f3475c8eab058a0f4c5a482c5079a0f4c15785d10b9201dc4228ab506f20d541ac82e90602062476a4ab5908a0b141e683d31d720abc2e481a106b20d741808abd15c6018457d819300ae032412f835f053201dc55a80e1018210942fa4ab580fe1dc42aa8b68908b0b141e683d316ad17a603f843301810f4e75c8eab055e01842e885cf0b92171c17b8eb706ba085405780bd031200b40e281d1030610641e985e916222be455d8b25168e2d740b184c104c221122f4c057120a2c8c76985e904ba097c55a4ed385262c6c5608b03019e058c2188ebe964717442e781830b8e2ae45918af7161e2d441318163098221121e9c1a3015e3aac7698ade879b0abc03083cd03a23b6c15782c50ba217241e98189034606841bc835505d23b5a2f8c5f101453b6638686289daf01ec1ab890516ae3b561498ae3162a2bec02b80eb019e043476f8ed18c521c3430b45f18be2186230dc61b15490f4e15783d3079a074403d80610182085c335c5970b1e10d42a0461b84622daa2fac0a30c360b042fa866a95b7065c0cd8ad6920b01d403b8af6879b0f344824acb8e221892482c2af0b920d7417b8ed900823b5a1e6ced10ba21734157807b06ae0a0403082c50b9e165c2c780a90312068c0d0890500ee0a645658215042e0bdc76a804100de022c0c08101005e0f342a04acb964a2b6c5798b0b019e10c475f807b02be0584045804915953afe02b8ebe9dbf2b8c02b843101453b7615780611db70bdc10a4905855e018410a82f7169118de38086368bd30a6403b85c70856155448282430cb217a430a80a3019e13045784ed98ba21734157807b06ae0a042e4835906ba0bdc1e983790372022a76bcb271dab2d5c1158aa49da700b42e380bd034610645708adb15ae2bac12e855509822412768c5d10b9a0abc03d835705023b421e9c5d10b9202a406983d29da3005c756c07b01ae023a595cb2b153a0f8459643578b923b4a162c5d10b9a17241ab8ead00f60b1442382af1da20a04769c1d704b13b464238e8516d93b2e29383ca9d8f) (ReplayFast.packedGroup 6 0x22e045810b15b90ae6066857b15c106d61c083831c3d042e1148aec8117166c2c7810b0572022c7848ef3067e0c3c0da464b8bc22d520dac229160e08a4110822505da0a6c0c480bd0176015403a81b516223cec58581cb06360d2c34786910e1a1c043258f0b04223d5458f41b58442089417680bb1da60c6c5928f4f06e217b40a984e110be06d44c64f4f96923c6c5934ed38b8e1724769897a9e7f15545a54eab858e3aaa784cf091de7022c15c810b017608a45bc8ef316391c1e38c87070b193c26045810b0b36163c19f830f05da3cfc1a18ed38b9213944bc408b8572042c05e80bb015e171c2cd858f0b922bd45868ef3061e2cf4045864d09822d047258419167e00b424b8259166a0c6c32bc34512f119361a28f3e81170ae45868f0f0176042c7798b3d0b36163c1878af500ea062405e80af00aa171c2e4808b166a096412a802d04b610645a084c10bda0b1c59b80cd052217d22f6c5c70b92262c1a389cc81170ae458680bb02163bcc59e8af50b8e172418d808b0367273427289ca811702ec08582b9161a3bcc59e82971e1e06cc0458b3706e22cea045caf500ea062405480af00aa03342fa825b04be097455b808b16410ae615c86570c9a3b4c2f682e9150e2cea2f6ced30572195c3268f0f1e1217b457a80cb031202ec02a8ef9058218ac0b18701156e186479780a3166a0a642bd8b449da7195c15c864d1d7b3d4c59b4abd870a11e41d9464d8c9a089432dc22916c1193632682e9150e196c1108b268cb72bec03a80cb031202f405780551e363c7c5a48ebd052a028c2148ed316d11936112864d15f22bec1b4865a8c9b062411280cb00aa01d40758ef9058218ac0af81630e02196c30c864d04423d3c1b48abd1e562c9a7abc2c706ed3d4e1188b42857317241af82b905d20d5432b4eb9817602bc2e481c503963ae232bc1a702160692312c16102c62b4455f804901190ae61af80cb0312015432b865b15ea01d477c86250c561c44380860b0c323c3c05182b9164208bc5a142b995ea01d41af80cb015202ec15c8b371e560b3455b825b1e7b00c47a9465b8cb608a4583465b83120894065805500ea3be431587010c32193432d82211e9d196e32d8f3c9eab149c2bb4f3d844208a479e4f5382c6021a46ccb551e362cca32dc05503123be431587010cb601d406580bd015202ec0e58295059a096c46c82429e9f062405e80bb164a072c14a80a304222ad42938ecd8aee2d8a32bc35f034e17442e781831e9e195c03a85d10b9e069c0c180550312195c77c86290e1a18d4075815f1d9a3d4a32bc0bb044a088432b4f53834e3d4a32bc65715f13d4e2e885cf030602ec11282211ea22cbc1ab8b5c9ea302f40578ed29e9f057c0c480bd015e01542e38af500ea03ac77c86290e1a18d40ac84c1082a2d027a6c297051a2d627a5c53f0aed3d2602a803707da01a2787c5c71e1d3d1e20a8b7e965b0a7c5aa4b2b817a02bc02a80650b8e2cbc7258419165a0dec1c3849716560f0a765c0bd017602d405785c716ea392c20c8b71005a0dec24b8ecb0439238e05d80b511c52cc6115823116613d161f083c49e87149c10b4f4188623a5a79fc5c70b920d0c4bd4f3d96623c6c5a94b0b961e3c6c5854f3b81962c7279cc22916f13b261af825b0599236614a81cb00ee186432680a30422149c2b585771d2d1b6646c89d48cbb1b6432e4b258b922c945a3807d1d913cde79b8b089e37074c78d4f3786362d5279ac41916b93cce0e982849e6318741e486ad8d261ab2797c07b0b9209c412a4f2d968e0c6c5ac4f2780fa21ea78fc15f02c63cac55e4f1b8b9201f413782569e2b0ac42bf4edd83a23b72789c055018a021c03486050c1d3be6075810c96d70c6c1204ac780c239ca508c077048119ae2b9866a92cf0aec1b3493b86860d8a43dc5c91e4d1a1639382f98e321a12160c055019606340d5810d1db2191a0e3c1c7158e0b0417c8a9885830b04341cf1b15f10be609a8afa8583071c56382c1026e04bc08e8b0515e22b5c2e7896685832a6416081c7158e04e457d42c1960a0be4160466980c610d41c283d085830b04583465795e60d5e06a827705990b0602a81c7158e1a0c174822f04522bec5798af5009e074417d82f703f62b5c57e813104b609dc1378ef915e22ac457b8905019600c414b80690c021c443128657021a002412141c78d060ba407c8afb0622071c092813b027e2b5c54c8b0500ae00cc1608afd1e3e066478986250e22180478d8af901be0a8c16682f900d20314558827715e608bc58342f987de2c1a160c2f71d863c1a0e3cafb0d062bc40e3818f1e2a0be457e41c785822be42e885cf01f2060457d8683062219a45648f2b15e6035403d82e9038e2bf449d82fb05462b5c1ab82cd00ae3c4c57b890504b618ac14b81c90e0221ea49dc68315f60c4457a8f1f044204a454c41c785822be42e885cf01f2060457d8683062219a45648f2b15e6035417482f705f20a9457a8ad7059a01640e38f1304b609c43158af7120a1c0414a887b8cb6090a334c5c910b621ec43782d306862daa160c5d10b9e03e40c08af10d062bec18885c90582216c43d886f06c23c5c57e821f05ee2bd2160caf10ba2173c07c81810d062bec1888599159201ec160847f0cd20d8457e82f9028a0104068808c8cd3))) (q (q (ReplayFast.packedGroup 6 0x1a0414c80a2829f15545ba40358b8e053c01a85c902a227bc1218247077a165c2c781a5058a15a42a089ec82a3053c121842d048e022c7938905031201540d282c502a2028c14c83d301d62b7a0a8c151029e0e020a8c14f048610b4123815107a61a420a7c2430696091c0458f270b8e06845a58b7b029e2b9424b8b750aaa13045384035806a090c216824701163c9c482818900aa05540e780a30b8e069447182c4839f090c1a581cd01163c9c48281890c2a1c4c319815901d6073c5724155806a090c216824701163c9c482818900aa05541c083d3014517765a5829916f50f4e0458f27031202f405780550b8e0694162829915be125c26085dd16a218ac20c870106f60e1c35483c307c22d321c0c6170e1a18a430987110c86090c0e6808b031201542e481a51d0a2c541c081ab15aa3be21c0c243085a022c05e80bb016a02bc2e384c115d610641c0838715cd090e1a5842d048e022c7938905031201540d18b4b16f60a6405186150e261abc0a783d316e9053e0458f27120a10b40c480550696091c5bd8b4b0532028c05e80bb016a02bc2e3841907020e1c5b740358696091c0458f27120a01542e38153029e00d40cf81a115ca2d2c5bd8497053229c42aa8242806b091c01a82c50346022c79385c70d22238e14c8adf092e15b45384691806a068c0e6808b1d0a10b479389050312015405186170e1a18a457184970bb900d60af834b085a091c0e6808b1e4e24140c4805516962dec58b829902c2058c0518ad1157e18547958e990e262ca412d85e70cb200d2122c08b1e4e2414120824503922ccc2aa8b2a8d0310b4123808b017a02ec05a80af0b8e130c20c8381070e2bfa2eec055021d0d2e0458f27048e192c1238f510986022c7938905085a062402a838301461854389865906361774120825b06951776123808b077a02ec05a81c50b2e163c2a082168697091c7a884c30636022c7938905085a062402a8383014618643808691077a073405480bb016a165c2c7854104360b34174835f0695176e02a80a30c321c0434886170e1a1a9c30a87130cb20f841be83c50a4e085c10d81c505d20904764834a8987022c793840d838e1a04584440b8aaa10321c1c29716590e0630b870d0d4e0dec016805507c23d0c1e242478af607320e7ce8515c507360458189017a02ec02a838115f207345ac81a3079a2b842bb8f4b01d6149c5b08b5b07ce10b424b810f1c860f220e6c08b070202f405d80af0b8e073455a8b631e962d6c213841516b907360458f2707022d1c14b8af906362a3c4828189017a02ec02a85c70b92028c30a87130cb20e0c5ad8e4b16ba3d2c5b1855513de091c2ee84c3039e073470f400d852e0c6c005800d02ba102c123438381163c9c4828381168e0a5c0c480550146185c38686a7017a02bc2e38b6107ce0e0c1e2837b06fe3cd21c1c0bd0176149c2948ecc8703022c7938905031202f405d80af00aa171c1c085770a4e14fc1c1829111c6067c2ed80a30c2e1c343538b0d04622bb45918497170a0f2c1bd8418961b022c79389050522062402a80a30c2a1c4c31980bd16022d3c574831b01d605742608ad99e022dfa2edc0bd015e171c21684291e8d0e0e1c0808b017a02ec2bb853f0a4e2cc47938905031201541c18b0f162e2c7458c828d03460f9c2168ad90146125c79843838702022c05e80bb0aee14fc2938f27120a062402a819f03422b945928b7916e20f9c24b842d0bee0f221c0c08b1e4e0f345928b31120a062405e80af00aa171c1c0838316122c7c79b819f15de03ac74b80a30c2a185c389870d0c661a9c0ae84c1170e392c20c8b8306f60e1c24b83c307c22df21c1c05501162cc41e68f27164a17841c0cf27120a062458b8afd15222dec5a5819f161a2b9405180eb0c2a1c4c31986af04861554260840d070205741c185db063a387a121c189161a028c30b870d0d4e171c5ba8ecb1c960ba45b884971e1900d60458f271696241405e80af00aa171c01a81c9001e090c1bd85551e413b867708b83084e2e1a777c61301453af676a8b749663069c4714b259e9a0a445a548e381160194598861b11c60bec17b81a481172c9475e857b01153a8e066857b16212c960458225045215ec5b04b0d8b8e10a42168b750d1f392c5b8408b8116068c3478b0b96160a7414f8b3c96172d1414d8b7a8d1f1a3c045819f034602ec05785c916162d1458f8b7b161a2d5412c81d304422cca586cb0900ea062402a8e970146185438986590c6602f405480af0b8e0c6c0e5824104b63a6c751815a9617022c0d18b0b161a3bcc05d822504422c92769c4c116b92c365858ed31e0d2c2e218868f031202f405780550b8e2c2c0e38af5161a241457b86810146155472584190c2e3bbc580837b070e1c3457f86a71e892c3678d822115e52c2e045819f1da63c24586822116153c26218868f0312015403a80a31da6184c388860b0116068c2f08075017602bc2e48b4b04aa3cbc12d8f3d157d3bce2f08b3c9da710c4347818900aa01d405186150e261abc04581a3017a02bc2e3841500ea10c42e385c90bc22a445ba84c115bb15544f7840d063a06d62ed81b48217171c2e4810b162d1a3e045819f034602ec2e385c9019603340628af1162e2c7c5888ab31e5e3b54587810b96360c6c2aa84c113dd) (ReplayFast.packedGroup 6 0x3a4c01a85c710f6208c07182b90af603045a082c500fa20a42aa8b3490471a3c01a887b0af60b142e482a5001a0d641b48e930b8e208c5b38e4b01c62da4060807d105215545a4482390f61a3c2e482a5001a0d641b48e93006a171c2cb858f077a022c162854b0a62208c56ec0e3018121ee0cb887a9523003415285c906b20da47618b1490f710dc34782c50b920a94006835906d22cec006868f054a17241ac836906be3b0c03a8055053a028c30982210e222c5459386431e3e06aa347c035001a171c43d80e3152210942bd842b103e1a3a548c87b01c62a4401a8075001a01542e385c9032e2d342bd8b0b0706028c30a87130d5e207c5b880631c962dd448180c105422b745a549038b8e01f479f8828903f0e0c59e85c70b2e163c2e483bd0a62152c40f8823151227b406082a116960b0c11f8902969b21ec59e807500aa10cc21a843716ea2dc4585838306fe14c405186170e1a1a9c1e283e716f121ee1e9857b169a15ec58585e110f52d4e0718b2c90f7065403a80550146185438986590c6600d42e385c910f6038c18d81cb0f86056c120808502be096c0488ac4969b17845a24b3393de05742ab85df01e203bc70f4b318e261aba596c07d05420302595cf391679130e261815c963b178443d4b1985920302586cb450a5a2e2a576cabf0d022d2a573c0a31da2043a002c0a30c26185c388870d0c021a9c03480050785106603f841895c73a4c0604ad980c20a8c0604ad596aa1a04562408b8b2e163c04548d985623d2a045c2a7011521ee5aa807d10f62d1411088d895a70a4414d8b3682a30ab40a8468185423cba01ac5c7006a105603f843308290dae1b58b3a857301fc2e382b88c5710cc78042b98866038c15c841887070b145bd4035898200d41c18b75055e0a943404383898218ac12340358c5613045c3803516a20a647a0819700ea01541c180a30196033458d8b5d1d8617845ba43838c5613040cb800d00aa172430b870d0c52091c5ba835d06b20ba45698383168100d626085c900692b4e1128b6906d22d72568c43b1e010e0e1808ef90705238e1188b788d2303340628aba8d032d741128b408c57130421b8f010c4b15ec5ae8231170918761188b5282a3172403e8259003e17442e685c900fa095412c80c103a60542261c00300d100d603e887b00690ae601080c081b3097406c415181ae0a220a7c5c900fa0ab412c802d0b8e10ec20c410b886e165c2c7807d10f60ab4045c5470aed00d612c8b4103a60884597400d801a0334062803515f22ac476a857b098500d630e810b017a3c0401a81a10b8e172415c89ef011617840a7408b821617242e382b9017602f4045800d019a05441218035033e2bbc4f1848d09c62e2427989ea8573187405d80bd0116003406681510486042c78080350342067c2e3831b15ca2dec5ba855505723bd45bb42b9806a068405e81510c3a0c6c15c8b708c3b02ec05e808b001a03340a88243006a06841e8cf270bb9090e7a5857b16b5042e00680c502a200d40d080cd02aa042c12142b981520fdc0e6c4f30899054601a81a1033e0034062808b1e4e171c2e48151039a177418e831b13de278c1c085550572091a1c0c49715dd0c762e38ae516f62afc24b8ed5029e29c20e6c151006a068400680c5039a0ae426082468573178476a8ac4848f17845c341cd957e130475e4151806a067c0d0800d019a022c79385c70b920ae40a8857b1e5a06d624b89e282a3003406680c5021715ec55d8ed51da500d600680cd0196022c58880351d0a2c5201ac00d019603145598ed501163c9c587803502162c7a01ac00d01963a8a006c08b017a02ec2e38035001a2c047258f4b0985003601a81cd01163c9c4828189017a02ec02a8151048e067c0d0838107a6028c30a87130c661964357861d1e96171c30e8e4b0bba0f4400680eb02ba0c6c18e8a9116ea06d420543d195de0f445bd461d95d22d3c5b883d181d60c6c0ae400d95ca2bac006840a848f022c79383d1048e02ec05e803507020b1414c81cd1d0a2d221e8c2470116073401a83d302a23c9c482818900aa028c30e8e85058a18ac31285c71c96022c79389050312015405186150e261abc30987110c0205441e8840b16d10f4605e80b500aa0dec00283d107b601a2315c03516cd18960458f271691187630a87130d5e196431989050312171c30e815b02b2002c2ee831b16e22dec725840b16e918760c480a9015e057c2ee861d0bc2189458b461d963e2dec74d831b04b6057400482408bbb192c5a5434b8c3a028a0a8c03502a206841a5438389822baa0e7c4c1039d0e061c0829705322dc47a58b7a87033c9c5a58b4f1e960e0a122c3830bb90546122808b1e4e00d40a88381034a18ac1628299039a0f4c48281890b8e13043408e4b16363afc5754681806a022c793890503122c6475f8ae8848b054c0af808b1e4e24140e6803507a6062402a81510702069431582c50532028c30b870d0d4e185438986590b8e13043408e4b16362bac0b0816315a62b047958e9904b60912340c4c1017a2b62315c1cd011606947428035017a02ec7a58b66870300d41c043d38af63d021c0c1a30697091c0aa8243898217840e7c5c71d2905562e38b711c9613045ba415189823a8201ac08b1e4e24140c48055048e10b401a8b0915ee)) (q (ReplayFast.packedGroup 6 0x13044db89a917020e045c144c38af617240a8807d054209640ca8407801a178455641958052007c2cd858f02520c1c08c4151801a05442bd840d080e130c0ca8aa716ea0e0c06d855516ca04ec0aac00d154e0ef403185c702aa0fe4037804300823b8c564889e832b091c18d859b0b1e0c3c2e385c90bbe13044f781950aaa0bb45a245df8636171c2e484c112f5130e203857b081a130c5ba83830aaa176e260836a8987163c2bd85970a96101c206859b02a20c3c2e4831b09862d045758b871de20bb44c044c3880e15ec261840c887f21741a28868839f166c2c7830f001a171c2e48a9f152e2a9c15f874282a3101c2bd840d087e048c203857b081a176c2ef83bd087e171c0e78b75162e05541c1855507f23b9c0a8889f02c62afa0e7c40d0bc20c6c1de85c70b922c7c0e783f91dce054443585ed82c62b122efc43f0246163c2cb854b087e036c2e885cf0b92177c5ba8b3d16e20e0c40f85310aaa27e40a98ee51155177e12384c38bc2163c2cb854b1706130426145dd82522da22edc57b080e10d42ed824716e9176e2c785970a96130454984c306d615541c144c38b8e172418d85e1161a27b221fc00d0b8e17245538aab155a0c6c2aa82bf13dd101e2bd85dc879b3b9404641518082036c02f806e806b13045b4400d82a20f3400685c9055e0d7417b803515f50f361e68151006a00342e482a506b20da457d43d3884a109c46c8b70832b0654577415182a200d434143cd806a3c1a162cf4d164a2d1a0a8c03515fa15ec0a842b9886a2c020cac55515bd054601a85e11611042e351860081df2d4478d8b2e806b003407780c30196033401a810b0d222c4403d8151079a196c59b4151856610dc75b8ae2821700d407780cb152100d607780cd0216065403a803501de026c0a8810b07a60e0c00682c50546018448185df018a0ae45ba840b0d621c3435380cb063a0dfc58b805500ce0f0c093848b16ed0f4e0a8831b001a00d407780c3058a17242e387c315b203bc01a85c70b92019c4ec843f10f50b161628b2a86d72cf41c185c70b2e163c2a58b710a622a22162c5e102162d14085822917150b06092830e82a303bc066810b02a206565ac85e116c5054607780c515da03bc062810b0bc22b52085c0ef019a030c01a800d0b8e172421b857b02161a445ac807b06361efc06082b1166e03bc066865a81e33b3c35240ef81de03c40a882c1058a0f340ca82251e210b060a880f101de003403285c905660d7456882c105ee186c1b542c185820dae2148b5c82a303c40a88f4084830d844e6415182a203c4212824111b22b441b58b71084e2dd21b5cad1006a171c2e4831b0c4a101c4f7424181e20904160c2251e1d090607780f1048210a42ed42438c9a17b2120c42d01e1054607881511e81065655a8b6282a303c4077800d02a210b42148ea082a310940a8410b82a22d1a078c0ef01e2042c0ca83cd06d5065608580f1001a01942e482b306ba065417b861a832b03c47a9822501e1042e0ca819700ea015407880ef02163c9c59280a30c2a1c4c32c86330486238c1588061006a01d400685c70b920c6c3e1815d0012090412f84370182035c56142439e4e1872085c10b032b03bc77b410b832e03c407781951e9a042a0cac43701e203bc26182c0821700d403a80550b8e172405186150e2618cc32c8225167a0c6c3e1815d02b600240af824104b6097c12e8ab71dda2c82078c0ef01e23c645ab40f181de3bdc0778b59032a10dc0788f270562090c5a383d307ce2d82078c0ef086e2d640ca8a8f006a01d400680550b8e172456980a30c2a1c4c31980f10bb605445a38f2d166503c60778b59032a00d403a83bd02162d1c79683d302ba0f9407480eb01e11d0e18d82ed12f5176e2e3884486d708941b544c3801a05421e9c07500aa03bc7a680a30c2a1c4c31986130e22180411c80351e5a130a160c225166903c65708b5f02422b3a077c00d056a0f4c15180ef084a03c41218f4081e30a8c1de82b90af63b82077c19707a60a8c7938061056a00d400685d10b9e171c2e480ef15d23b0c1ac835d06be0ba418080f104860b1416080e30572030403d8829030615543a18b1b02c62b02160c00d161e2b7c07180eb01820b0403d8163157103c603a805501e2176c14c80a30c2e1c34314843513d52ba607783d305463c9c03082b5006a003454982431206155c2ee49038706038c15c89030181155e2e385c90aad2a4e2ed85e10bbf10d45b845db886e10d45c140f1886a2d3a077c3d3054600d400685c901de0d74174857b058a03c407783d3001a0a8c2e4835d06023c9c01a807500aa2b7c15c829915d6028c2058b310c2903c603a85c701d6125c538856d1e1903be1e982a31e4e00d403a800d00aa15ec12280a30c2a1c4c35780f107a60a8c077857b00c200d400685c70b922c742abc31b0f862b72077c3d305463c9c01a8075001a015421b82450146185438986af01de03c65a583830572102c5ba40ef80ea015405186150e2618cc05683d30546018401a85c70b922c7418d89ef0bb605742f085df16fa03c40778a930822091c2ab8e1e9207240c5ba49eb9df22ba2205c37f08151a3e2e3868e93c72a0c2718a7090f7171c2e489eb09c6278a411c2c7011d1a3e538856907910f4e1e9868f0b920a94006835906d2) (ReplayFast.packedGroup 6 0x3bc0e8808f042a085c1848527035e04ac1e283cb093e2c12077caf915e608b4583408f85822c0402d82b1001a2a6403081d1042a04d409482e90ec1023601a803b1e4e15ec2064035806a2d9401a81c5011d00d604780ef011a04ec091859b0b1e0c2401a8242811b023c077808d0bb903be077831b011a00ec793800d0ba2171c2e685c91546101c0a88195139a0aec4678aa50502074408b4195801a38a20a8c03b0ba20dcc793800d154617442e385cd0b92045c0e88a9d0502097415f88ce822f00341608aa9056201842e385c9042a0bec54b82bf03690236047859b0b1e15ec0778407024604ec1848b6d011a05445b4408d8076023c2bd8f27080e174408b85cd032a0a1c02080df00f606e4046419581be0a8c0ca82cc822f04ec08b419586e2037c15180610b36163c0918309036e27a410d80250cd62b620aac19f0181045e030859b0b1e39cc091830881df00ec047800d1e4e2a8409d8b48811f00ec793890501de023c5ba8ef716b22c5c067818b001a2a9c79382c505620b041e98b7100b60dfc05186170e1a1a9c21b85770a4e2de41e283df0e462dba047c5d101de0ddc01d8f27011e2d7458d8b5106c206ca047c03b01de17441bb8117048a090403d81550636065406e8f270ba2165c2e68e270a3a023c0e8820084833c9c12042459e4e192a08bc03b01de17441bb811702a906562e385c9008601047718ac910d610244374117856210dc06e85d106ee3c9c030824100f603040d2811703290556793800d0b8e17245508aa308562a6a077c03b1e4e2414030800d0b8e065c0778aa716ea2d2c58b80db085213042bd8383048a1554412815516e2102c35886af0e1a1c4c35386150146031c55f831d008201bc09583db16ee122c34740ef81de15ec12340ef807615ec20380ef061e0a8c03084c104860bec0d283d10aae0c6c221887a861f17845b640ef9e4e17442e78375061e060c077430f81b60a8c03085970b1e0104037831107f2150410d42c1887a2362045cafb001a04ec54c403b8076022c57a8af9044e2c1a0e2c00d02762a9a045c08b0076071459e42b9855a15da0e7c05d008a01ba0e2cf2916b105462e4831b0571022e0e7808b001a0712045c151039e00ec2cd858f0982022c160824282a300ec2e8837302a2073c09d8406839f05440e7824683670c6c0d941cf807605442e8837706d6101a0a8c00d039e05440e2c4471555054601d81c5039e176c0a885c9055a01f412c81d30bd9073e0e285c9055a01f412c81d30076073c5a08b5d043e2cba0e7c03b038a01f415685c904b2074c00f80170b2e163c18780a9017a15dc2ef81cf0bd9177e016801f001a165c2c78aa31c46151a187c5cd0ba201f415685c904aa09640e98289003e177c18785ed801a3a7c54f45df801a2a8c0688f1c839f151c1fc806e838b00ec00681c51556073c223c13b16d1073e5a8831b16ba17441bb8b1b06c206ce2e385c90365071601d81c5088e05440e745dd8ba204ec1b941cf807600340e782bf024a022a2edc00d02a22a8a223c4c10116003409d8aa088570c6c1b089d508122732047c281011d0e0630c80a2838b174401d837706d60712187c4c10ba20ddc2cd858f061d0dae2cd858f09820c3e045824302520c3a120c5d10b9e1734142818304820c6c1b584c10b8e17244e688cf06c2097c559436b8b8e17245888abb02c6130443542418b8e2d1c55c8b0f02c60d842608872838b00342e385c915422a8c54d82bf063609020a8c4c10276022e2e8859b0b1e0c1c1b98242807717240a880af017600ec581857b081a1a0412c8ab1002e003454c841b1c4e2bfa01dc08b167a00ec5a58f1b1652088c5bc403b811615ec1c1815116ea00ec2aa81c50152067c0aa41c5834a0034553813b16c9022e2cd858f0af607145a0836b061e2bac176838101162e121c0cb870b2e163c2e4831b130615a42a1898086d7071400685dd15550ae62aa86d8838b166c2c782b90af600ec0a880bb015e17240cf840707f23b9c0e280170082096407741c5815202d403740ef8b8e1724325831b0982178443585ed163d022e11180ee807701d40a880bd1dae022c77081c516ea2cf41c18b711d720dfc298836b15ca03ac1c0855516962bb478d8b290076177a1c0c0bd0116176a1b5cb3d017a022c1c18b710a62163c2cb854b0ba2173c2e3819f162e13041b5855516962bb43408163030622720e2c151038a02f40458246838b166c2c781c505730c3c0a881a5098206dc12141c58b1e054405e808b0ba2166c0cf840702520c1c1ba81958982090a0a8c00d0b92054403e82a104b2007c0ca8a9901b603040e283bd057107160ca857b16122bd45818afd0b36165c2c7854b160214c40e2830f15ae0bb422341c5832a003454c812915f506562e4815100fa0a8412c801f0986054411c838115da3c6c594803b167a01642bd842b07062dd403a85c900fa0a8412c81c516e20dfc298819515ca03ac2efc00f0bce1c4c3528b22832b00340ca8aa6870317240a8807d0542096400f83810987038c21a80c0832b054403e85c90542065412c44478b8e26dc20489c4870315ec12385c902a201f41508259003e15ec20380db0b1e130c2cd830f002e0e04260806f088e0d1c43d43818b1e165c2a585c707022d1459f8b43098214a44db43818b8e)))) (q (q (ReplayFast.packedGroup 6 0xe6c4d484228da31b441cc839f106a158454e46d1920a1b4220fc41f1062236426884d90da220843a586c10736114c4348470883f01e403984a1153e238c3a5839b083e1ae4360886908e52a7e03c80730da617ac1cd841e953b147454dc5910b7d2a6654a8a97904213944094a9589a6117c23f4a9388be120a191c34306452a4603a807310d205aa2aec7150bca1572547c2d1068a0bc2544c4cd0bde157a1c4c59d0a3e1474029838907652a1e26a83cc93f30ea472b49ef859e0b8a4f6c07500f2113c22f84c5104127ae360846e93d30aac1ac49e38a0e141401749d988be0dda4eac59306ed227e03a80770666227a4e6c2c31631271619985d893531ae4482c6c11ca6204a481c0fb02d523de2f784cc91b301d403c84d109ae2362471c07500f2136c26a88d99042209440148d78e2a0b4c7828324919f155c2d48790913f1f243c8889d85a60c92423c8470ac2179441a85a50e29211603c8077108921ee0f6826a90df01d4039886b835205a2434c0fb0f21211e03c80770ac220d441d884589f6157a412c4530989208e00a81fa903f013475447bf832e06740cd8ce48ec3015c24b865f1c86044a045c03900ae031c3a1808b1596182a3a1c167010d1c9626c81868e4300dc1f083c50e3f042c0344711807a1c42306c0870c1a06b2086c19905da043238ec18d01ce123c08784a70bb618ba38dc04d1df51c6626d85d88e2f0e441c785a28e270e2c1d9427b84f63bea1b6c2a501be0db4166471183d603f2387c05f03460302386c36905991c2e0248efa8de70d641ad83350de51c2615382cc82ab017c0aa47058afa1762381c2cd0e0302fc22646fd81be11342be8e2a8def012475446f181aa012c37846f385ae3922378c2771df51bb61be83c28dcf03cc08c41b58346017c0da460d8c1a1912372c2d3063d1b7e26686dd8bd6108a36dc05115791b6621a8e448dab0b84337869706c51b360878e41001d1b2e21a844c8d8b05e42ec46bd81ae05ec75446bb870a0eca35bc02d07691ac60878acb0c3d1abe24b81128d4f190476046a188d603fa34fce4f03f51a4e00f81fa8d230c641a9468f80963aa2346c43501450a0e0208ea884ff0a0c2ea827e8d0738ec28b4681809619f606b8ea88cef163431f83648cd705d40bb85d887170e2c1c485a284fb012c13e8efa8ccf19e4336430d81c21132182c3050b2a0c32331c07716d5102e03c840a8cbf10a4591465b80e63c4a32cc5c91c99022e0c6808a8987018c261406980aa01a228ac5a50a29145e2d2851682af01d40ab415980ea05620aec07502b90f1e02d83c6878b016c1e2408780e6021a1e1c05b07850f2e02d83ca8793016c1e4415b80ea056a108c0590421044e02b8112821f015c087411180ae0442086c05702190b962d482e485c716a417142e78b520b9a239c5a708e511c62d3847088df169c23742e18b520b82236c5a708d914662d285188a23169428845138b4a144a32ac70f0e11193638786f08c971c3c33e46498e1e1b92267c719099d190e38c865e8c731c6431c442b8e1a10aa311c70d0c4519063888eee8c7f1a8434f46338d421a32318c6a10ced18a635086668c4b1a8432a461d8d42190230dc6df0db9186636f86d48c2f1b7c36246158dbe1af2309c6df0c7d17be38186fc8bdb1c0c37945eb8e061aea2f3c7030dcd111e39284468bcb1c9437b45df8e4a1bb22eec6930db5176e34986cc8b9f1c0436545cb8e02192220bc713082d163639085ca8aaf1c7c2e544cf8e2e172a266c71d0b95132e38d85ca89931c2c2c644478e0a1632007c5ef001d10ae2f5800e882f179c007441381d6015c75841b3831606ca206c06113d1101e2d488d687b316e474043d780fa39721eac0631c45024e03d8092842b018410a43d380fe104a1e8c07f082d0876030821c8433018410c421780c2085a10dc0610435096603e825884a301f4128425380fa094a12ac07d04a9095e03e82568653172419443cd8b8e132a1c1c5c709990dde2e384c88233017c08c409180f60242037c05d00dd0cbe2e4832e8657172419543278b920c9a1b5c5c7099d0d8603183d4863b018c1eb408d880a0232187c00d0bc90b162dc85be85830e3471b42bf808a38b2123c00d155509160068aa8848700345514241801a2a820e3c00d153d07160068a9c836f003455341b585663c720d9c07501d205840ab41af84d605fe339817d8e06198a0a8c337050103be0bf85d702f9028e03183d8811b00d42e480ef06aa3aac077808d006a2a1c0a8803a811b02340e380351d8617442e785c70306028c260889f159204dc27a89e28147003415f80a282a3010401a82a50b920d7405783551d22208a08bc4e311ed03be01a82a50b36163c2e480ef0616068c1ac8eab02a200d42c7859b01de0c2c0d7808d1d86071c2e885cf0306171c08e8116835f163c2cd830b006a036c03d80411d8617442e783cc832b1a4c35b408d806a03bc0468b4882a303bc01d41179592130444f40ef9e3200d2051c00d1536071c2e885cf0b8e060c54a8163113d023e3888630811b15542bd88468117039c086403b801a2a9201ac03b1e4e00d4581840d05822c04213837f011a022c793890515fa2bc40c782c11602016c57b829715f2033c05186170e1a18a435386130e22190c1b082b1001a2a64030859b0b1e) (q (ReplayFast.packedGroup 6 0x30022a2c5490b2215125bbcb7707de0f946ec4b779bae0f9c6ef4b7596ea0fb41f08dd896eb373c1f38dd296e32dc4687816518fd2dc60b3816118dd2dbe01080110ac20ed255cc19315712db60f8840696d72dac5d18b8d02c62e825b5cb6b172605945e24b6b82ce05845c84b6983d61e925aac33516a92d9e2b0851c96cb0cdc163837896c716ec18985c096c315942ec4b5f88a211b236ac2d10da92d062dc8b408e430df43904b5d95fe0b825adc06300ba31042988c36905f1eac106882e85d70c543d18783044a088417682eb0da92d661b1863f0e592d5e10f8c1296ab13540c04b51844e2f925a7cbd9044e2f6a5a6c229046234ca5a5c4d50bb12d266668ba7045232fa5a3caed1e452d1611282211ab12d0e2b285249683018c0308b3f8a06151a59ec06300ba30641128db4966f02e4053844c966b0b5c599c33306512cc61be83dd07852cbe26d847c965700640108027005a11842404b299a7a089469c4b27815a02ac2bb4b25870e1062591c1db04292c86260815c8227064c0758112963f0e542d14b1d852a084258dc0d100dd2c6626685ef0ab12c5e2f786d28ff30cc43fc4b1580be01740e0814496231a342014b0f89f61442585c45f07991c2e2ea85d303061c2c0c04af98a061472550c51f0a3a014c5504af1874a0eb40174ad783da0aec1364829868a0d92049c04d0125206e2d48af88f7b2fdc6c283e11b0d1cd657387348f4b132c73082e08f4312d42e147358e6a0c5c3b885c10eea206c3de477189761d4618b85c48e6b0c5c39a87a10ea212ec2e18771016602c405785b90eda15dc1ae8569068e37323a8c31715e202c4057807d0f4a1d4411f835d068e36b23d2c31716160c5c56b87a5047e01fc588882895af2b5c268807f161d1e9605880af00fa0d746d647a1862e1e843d2880f901213844074b078b7217023d2c7a510371394271881a95c302c43d7c02504291e9618b87a18b821dd603f87578b260daa39ac07f0eae1ebc57087a713b21e842d385570c2e1e943c8838309aa1cd407d877495c32b843d74757862e2c54578873502a62c1c3ab4b15862e01fc3d38b1189a22c3e1bb8593161b12ec2e14b0b82a62c1e03d808518d52c162648ae98c2e11b2570c4df0f492b165708ac506362ba257fc5e70ce52b9e19b807b00fa0b1c5734afd85a20b8a578c33900f62bc257dccb102c6312a2ccc5990b192ba603d8ae915892be671c84068f1f07ac0f6878e95e713ec2894ae180fa2b84579816302ca32d2579cae100f601f4627816118f52bc626c81bd0305276603f84d313b12bbe1718aed8c621b1a574cae905da3284670816718c52bae057802302312ba603d8d09194e059c6334ae78ac60a12572c5ef0d112b8e26685e70a212b8603d807d18d2342c0b38ca895bf17bc2ad4ad7868e1e9a56ac8f70ab52b1603d8ac3958a2b0c65b816518f92b4e17c867a958b2b146864ad185a639aa567c1b906e92b26482846c958b32ac0b38c6c958705840b18c54958305946404abf8552075c10b4abd85462aee0e8821686e33ab419d8ea881bf037c1b882cc957303ac4234ab78462363255ac5ad0bc52ace0d080c095630a841294aad9b5214c47044aab89f6145a38fc71f0785176e2ed8608953b33fc680852b19dd2a5e15282cc9523186c2ab46a1807e1a824f6c2af0429236623584a48c430fac235862100d1233e07380eb188d188631080fe90d3158c77d484780ae2b9a41dc053005d07260e48261142120d628485bd0b4520c62178529078920862ad8813867e08e419348039cc21a623fcc34d05ae0c9a3f3c4bb0b891f2627c85128f23114424d846e8ed7177c370474b8976136427a46d189ae1762192c4d708f90b962dd85c082d7233c3b582e502d61114418416b8c2601d403983250e9605ac07c86d109c2200c54a88208ed7184c03983250e9601d40b584b510d2200a368c32515221d2a192c325152d107e155835a8777117c23e4325864a13542e383ba864b01d403c807300ee175419d83350ed61e443e482d3064a1a240be85ef04d6078c0fa88350a3e20ec27b855e8777211c2ec42e58ff20b9441883bb083e200c26984e11041166630e816a87770b9441883bb10261dac3f386d1100611f42cc8aa48da30b9441888130ed61f9c3fc86d11042171c55248138776204c54e880308fa21ee2c985be90270eec46c880308fa21ec2cc881291b30b9441888d901f21fe436888211556171c1cf88138bb2158441a42e590260b943b548138ff22ab44098e8715490b963fc8aad0776236407c8ab1106a21ec172880290f711f44f686d302fa21ea172c39f05c92ac62df87f9155a204c2c78aa8955b135c20f880290270eec46c80f90ff2175c2df859308fa204c4018451093a169c482846e913f192437d47e7913e0cec19b868b0e961f9c309886e8da301d403c86d110492aae2d384a10cc3241423942e58f2201cc03b81f504d61984730864905ca162428b4aa98ac21762553c33b154b158c2ec487b80e601dc43d43bb873201cc03c84230bd61e442d484cc87630ec400c83ba9547014c1dd4aa1870e0eca54ec5a700e601dc2ea84cd02fa09ac0f18a9d106a2a7e2df85910a3d2a7603b80730b4e13340be887a95330b444d4c63105c1241630b855691c7069c27a48d98ff22a64401807900e6) (ReplayFast.packedGroup 6 0x158c2b084ab178a07f46454bc58ac2158c5e24c199dfe0f4c22f83870905305e77f83d307260f323b7c76f17da01cc03b84ab0ac615840fe8bc5190d304e00b80190eff094c05f83d28edf12ac2b183d70ede304c05f82ad07a60e343bf4c1387ae094c01683d3087610e43bfc07900ee15140b5877f17ff13f42af4bed89562ffc06b8bec980b161c2624bed8ac6158477d804b00f201dc5f68bc51aad2fb677d804b0082005c1eb825305422f1403c8d5b17da08946a84bff81ae158c77d8be580322f6e21983d297a717542e98bcf879a16847244bc583e207ac3b2476f80f201cc03b876f0ac220e40fa826b0cca18542104bbf80ea01dc44e4baf815602b412988f7805a0f4a3cac4fd1511152e298854b02d51dbe2b1876e8f1307d4135478183a208523bfc5a911ed17ae26685eb08411bfe16b83068957174c03c80730ac21e543c688450dfe185430c8423073a1dfc25587890f021e1c26f87848f03174c3ca85610f1a211437f861500f201cc211839d0efe0e843c0839908be12c423e44ab80ea01e41cc83a10f0212ac23e844f08be13143c3471f8a9e07b43e440078546086a002c029002a0802000c0050002001c38f4bad85ea08625d5c1d104311b9e2d0830a878f0df41e3414d8dce0532048c0d701212c760e58b1c974f013c0844ac187422aaa0a4c149158234425d0c4d708fd2e76724826f0cb12e164a28a3301f6220a141c0d105052df642483a1108107fe0e981fe8a17168c1c5850b005d2dde1ae835b066239221ebc1d707ad2dd65ba883f03e221225bac1eb03da216258ac56305992a4626c8aa6860715142a0830302311fee0e8821c84fb0a8c10b40b985a2387a010c27d0172008402f87fb07ca0f9c68147fb80be01745df83e317811bf60b386fc8f07114c236473d952213b2175c4ef0bb109060fd8522817309f405c41cd86d20d6a0a4c16702c231ca05cc24101f22e1458a802101720f940a480b7016a018424b87d7062a1e8c1a2835b05d6365205cc2410172008424781cd170a13c40dd873d091e03e43c180fb0ff62cde43d847e839b03e45bb40b9848203e402f805d028a008412083db0172029c0e6844c8c370d9c276861b0d390736053805d0022125c0dd873d17a605947548b9c82932dd41ed80b9014e073402e824101f2017c0a446b183361a4e24b810e8043008413ec6b107b62cda010c24100be008402e80f902910086358827d0482018c010869316fa36fc1f78dc096fb1a4c13e806300c22df41f78b9b844a36825bec06300c208946cf4b6f9746104237ec263010d1a4e09f86b0848b0e7c24e8df8804300841ed8b3707b6018c5b78b888043018c02e824501f20f6c05c80a70042004409f8b89089a1bf41d983b509e211fc2ce851f04ea1a4a5bac24101f2017c02e81428d630f6c05c80a7089a090407c805f00ba12ec0a2469380221a4a13ec06300ba0914120805f18322eec0738b7504fa30dc3588bdf031a043c76c8647170a13bc5cd80c716f92e6e27784e900ba018c02f8bbb031a09140d6816716fb2df45cd46b180c6017413e813f186d09f602e806307b60084008827d08d211ac1d98c2c84fb01740318bcf00ba018c3588b9b014e0044754805d00c6017c5dd80e70326043c3138e9d0d622e6c24c80f902be03fc01e8beb028a029c13e805d00c6091433546b180ba018c02f8bbb01ce2f3c0c986b117412e8e54a83b2974300e40b280fe9727188c31a4b75970a01740318245048203e41ed80b9004200445ba84ef095e0ecc5be8c2d17360f4c20d8c3496f7164c23f4b7596ea2dde02e805f02892dd602e806300be2eec279848d186d2d6e2bd854484832dd45ad806300ba09045bd8c1884832dd4120806300ba2ddc09c8bac96f30a3c5bc4b7796b62dd45bb824096f30a546024b7796f201741ef8b7696f3017409c8bb096ef04e45d54b7597260fb45bc8b7516ee018c66e4b7596b6018c5ba4b9396f22d6c12080631b9e04e466a4b8b8ac22be22eec4e70bba18ba5bcc3e707c22d6c120806316ea04e466c4b77827209025adc24107b62de45c24b3d8c620b9a59bc4f3166d090612083db004200740088b8509b2135c1d98b5b02122cf25adc01d00220424031805d16b62eb41f58cd496b70f941ee8baa967b018c02e8baf19b60f8466b424197162d6c5bb8b3d170a0f945c98241044a332a5c9c061048233125c5cb3d170a018c0308b8b0482330a5c5cb5b167a2e140318b8b048233225c5c22516ed2cf65bb8b5b00c22cf46c582251b6d2cf6031806107ca2cf46c34b7780c601745c58b77170b0f6c59b4b7784822dda5c1c3e307d230b25bbc06300ba2e0a1b7c5d906de13d25adc06300ba2d6c5bb8b83975a2ebc1f18bb096ef2d6c5bb83e707ca337a5bbc06319b60fbc66e4b5b80c62d6c5c28b7696b7018c02f805d172604c427a857b17060184031854500be01745d08bbf17fe2d6c24b88109743017424583e3101613ac5f04b9380c601745c5cc19183a0f8c60f4b89971237e41f78dfa97130fac1f68e08970f0f841f383e51c012e161ed813109ea2cda5c1cbdf186e13ac5dd848d10152e0657f851896ff30e41ee8c3296fb029c0088371154a3ab2120c13109e9036606c8240811b02341234b7b983e0f7c60b4b798042004425783b296af140c28f454996ae))) (q (q (ReplayFast.packedGroup 6 0x21407d85a7112e13340be8bcf04720f5c609826904d6042410f8c4c8107020c2028420839303ec1d085a70b15020e0ee856314b2061404185611092169c2658e610aae185c07d8794810715842558563080a2c7c04186fb1095020e1d085630ba60c6420280fb0d72020c1d085a71632133458485570ada15a42f386170ed22b0423881e90392115422b85f2860f0b5c3fc834d0b760c4c1eb8306963f169c2b085630efe242a45cc01708191bee3b786fb0c9230720c2c8b903ba158c52c840504c215840c28858917307742b18561080a22e2564c5b91d0522e621088b894b3174c0c18bd2920b169c26643958b7a33841ca48a5893a1144650483585a216d422345eb89fa15a4635455d91e2229447945178b3e1962263cc330f2112de2288ca115f911b62d38ac888470ad42bf441d810a2c7a120c4b70b7d077652c8b3d0aba07742118853083a0904444441d880a22342d484cd0bde1dbc4458ce10839108e2ae81dd084623d40428955080a16a42f544238aba09040ee855d080a0d3c2d48405099a17bc3b78b2919c2101447888f3083b2c642dc8567072b24142a0434f9166254404285a50bd5077652c8b3d0aba0774211834f109a0e4c12088a8872707d41d085a70aae132c30b86490a2e161c27c846d11561264162434f8aba09042ae8a59167a07742d38ce10b92101420e84cd0bde0e4c3fc833104c21dbc2ec88a7098e16e4724832b0b3e0d3c59185468727169c26685ef099e1c9c670840504c221dc3b78433114e0f4c2dc8393072a20d42a0886716fb159c65b441d8b4e10145be841c907f07d430ac2d105c1108e41f824110b6101442c82618742169c2ab84cb16121854324842304c22b0259ec4d5066a2f3a58fc5a70dbf0e8436f4a6987262c7a47fc5a7121a0e842ab861708e2114447f49ef967a16323bfc4cd0bde1dba0eec1dd14b21dfa35cc0fb08461ae43608471089e0f323bfc0fb0b4e1634318877f0bae27bc724477f879a0e4c5ed41858b4e155c30a8405030907762ae81dd04832f6c016801904811dbe27e85690ab107762ae840503ba10862d38a68881f038c16641dd8b4e10142ab88b90c2a0616042842083071dfc609876f07ae01fc60b8335030602fc05e840f1c7e0f340c28e6303ba164c08d813103720c2c1ad4a999532163260ecb7515812eb64868b29810a17aa52cc55d08660f4c01689eb84a60a8459448bd8b4e22f23bfc02900561dfa45ec8bd12e20e8404286de84830e541c382408abb0ccc620855d065639242cf82dd05ae2eb452c89eb06b52eb605480bd07a600641c38ea9050e14741004b0b835219da544c3450ced29a61d0841c94cb0b5c1964a59815602fc16183d3050a006475449eb858e0a04340828493630d14645458b8aae38e417186170b1611c2452c56916311e561628499161515762ae824d114a1e54137851f120b0e545ed48a5914a00ac5ed48a58a06147c28e81f9070e38fc1e9489788ce0f323e4c1f10f911e562bf866188660ae220ec5570c2a10722aecbad0472338419985c9080a19842ae8b8914b2176426884e314c915762d48a690f2a299c544855d09ee159c6404661975a16a411c8c410666172420285d909a2198424c82c513d62e241d08905114a126c44b4905893216a407d89050b7e16342dd863115fa26c24f5c9eb0f2a29ec24d8a8c93d72a2c24d8a788cc316a411c89eb1712198468688968cc316a433049eb93d629ec2718a8c93d708e44f588a19142138c44949eb8b5203ec4f5490588a22412330c0fb074219825d6c239066617242028bad0bb2134460e4d0b87422d7a60ecd0b12db30744b64d0d88a20e8456448358b920b5c41a4d0b8b4e2c24680c96919cb138c4ad4ce1871a10e41e94c4189aa310266dc3451341335e27d8cd59c76144a58cc4fb163133365c4878c938b17244e24ccb817a0d6a664c4e314d91f4601087d0995702ec05e8caa998b03740374cc3867e0bba65bc5b1068a178a602ce6d0dc92b462d48ad0962f399441246cf8c2e1ba22c1c43b055a32aa262c6cf0b02160c2af8b1709891b3e38a8a890d9e301265ac395070e14720efc1df03a6147a655c259005a1062654ce6f0bc53286576846e991717e457e49eb9512132c2c389ea990f140c6404a7789ca29da0b6c1a902d924164828470990316e42a04c7d8cda0b8263dc4e314a11afe22988250d7e11b2639c4e514e931be00c8200829b05340a5489d913a39b42034c6b877e14ca631c0fb0f2131062e389c498671b1c3188afc8a4707e42914c2d86863c5a3bec0210ef93076271895e97db03ec5e2c47315da0b9a5d6c95112aa2e262d28b08970f295424f8a32969b01bc0a14b29855a15fa590c3f70a891a1634285e2961711bc2c582e2961313ec54445998b4e03ec2cc473d83521cf2306c0c70c191bf606786fc96072d345944b01819606b23b0c19b0ec12bde5c38b8895eb065c590486981ae21a23a5c1bb0e951d0e01c87428cc70a5c331440b884e102a32fc05b0cbd196e018865a8a97134c58541d983b22eb21b8c0d706e109ee06b827a829f01d42e380791606392c580807715ee3c9c57a814f1612165c2c7854a9637010458d46bd80921af25d7c5630ede2ebc0568efb17a600641e84baf8ac61dbc5e98efe8edf2ebc6098efa89572fb43b7807300f2) (ReplayFast.packedGroup 6 0x9620d0c1a101dd3a4e77f80349d13141c732470181561c02743cd71187e08846d44e85850e0a2416182589ce7068420f4ca9868632a42034e6f80de0512257c4af09e9388e1a18e22838b0b4c0e24e6d8b920cd44d44e2383d6388a735c07d1c9139962b0851e917f0d141a188be838b0d0c19040d9848600d406c81c49cc7029405882cc9c9f02fc7274c33815230ca593cb271b9d3976029851c9caf02ec75d470381c61c0a384cb270e11393e05682cc9883074c12b41d58b3e075462048238052208a726c20d14c538de073810e9c5b0b1c14442058556096206cc20501b117e62fc82e09c570abc10b4e29856615da547c5b1151d2ae624b8ab89c4f0d0c1b24e239612200c2034c3787be30da70cc45112b1199e30a8667151d0b662de82d90b4525d61a18974981b00cc0344b45981a2f9c5a28d4e9c2f07ac11942db83d6101a16cc2d905b50c1603080b7060936de0268eac981b36dc6064e13886623fa6fcce130bc237ca16dc2db005d36f66de8c29044a365a5e0cbc1092e30e26ebc2b1042d373e22684370afd37361d985050a3d264e4c98569132136de115821f17ed06c660f8db9044a3632080c101036203ba6a8c1b10349235e2d488d68caf0d0c32b4d3386860c7a606cd7b168a3032000c05b000127264e48347130d3446325872895572aac6bd82291819343626a8376980b101c1a18c0499870b4c168897c96bb343465b4ac1841a3952182c05f016a0d641824aab844e08c45fb4a8d92220d1c4914a5b937238524d4c4d90bb1258605580a906b5156627d855892030a941ad445388a6114450948f993521b1a42dc4bb0589045e08b878290571d2c01e42418b760902321ccc304d9145e0c28a7e89932d7455543078c861a5a0c1c5b705a2132208bc6cf155500f628b81170306241c01e8307137625a437fc5a905a22da201ec1170a2e060c4838a23007a25a42d482bb0dfe388201ec183022e145c546882d1056057c18c89bb10b629fc4b48a7305a2296422c85b70079216e0c181170a2e26ec42d8a6109b6344242dc183022e145c48385a70996398444b89688307045c47c818310b523e60c18117066a354416b85bb0b4a1c542668e170bca179c410890109ca23e44ac81f515822aac529839d1d0228e2480c96112022a040fa8ac1058a2aac52d84b11a65354608b81831aa224046dac4e511f1354608b81831aae07d46a8858b1b5b13944d54d5792c213944ac4d5192c21da44d94d3d868a26ca699c39d1481344622f8cd69a1f126c6854acf862e2b3a08bc1830a2e1e94270811694a316e473d41178306045c2d284cd0bce2942538c4db109a230c66b4a5189c62ad453881f515822aac52883991099045e27081169a1b39bc30a4cd7820a12d423f4cc989f6156a650c1f11941060e19a8a870b42392426a81830705330e31486ea9943185457f8af295bf133427d8ade9917083429a443b887629a420c4c818b4a335a635c5a71c762b0236ec3a1069d1b4e36e86d296470ac45914c418a3a014c0fd4c33817a113260ec3bf1c11305e271895698273a743524517866a145a5e9c5951d052f3e25e8750975f0e6c2364bad8a3e14740298b1f9d120eca20fce49083e0ca234fc5ad1479145e58f85610a2e147c029869e856f0af415b838096b307442a346198736394a280c2b1042913fe1688a5882af074c55840b98ac22d5a01ec5a90996398430a803d05a2155c30c80b90a02195470c819709fe03a40ab4b3d8ac214920abc1570c6e003a594c017005a0eca58fc59f0a0e1bea584c2bb06c52bbe00d8a9895d329dc193424f803e078412780c0956b138c270895695330ca4195807d14ed2a0e03e832a94ef0b7416f802e94b316a473548ff870e0f4a426c4db1099208627e856910422ad247ac4e31425230e2c984750b7d150e5ac85e28a2f147428b8524887b151c2a1843d1c8922f665b834516b11bfe19f85bb05ae0cd437f484d896a213244bc1eb0c29148628185208dff0c9c1eb86fe8a17172401782dd0a15223613182e68107020c20a485b94ee2a0a426c1050909212e25a87508107152c04148298ac627123d2c4e119911bfe18a86fe8f2b0a8c2bf476983ea162a37dce4906520aac12946d5870e01441da46b9896611fa2f9c1a91051162e2d48a988adb0d14710455d8576388222bc5690ede3a9455a44218b920b5c2dd85a2883b07ac1704395868a1b521a7cb0f15d21ba2135ce3b161d09860dc818683bb114c236418589ca29ca041c415010607742b1840514b20614135888d04c223d2135c18503ba158c52c808304d6158444485a9080a2c641a7856911150d3e2b088890ac621040fa85a9080a132c58c8e610ace18541ca886084d706142d481dd0ac6020c2b0840504d62ca41a743938b521e921a7c5a919c215842b185d5080a133c5848b190aba19ec11c8567190215141ca859f040e230c19382d10b62330a135c8f104c316a4594418583ba158c52c80830ac210141a78852810707742b08563080a296404181851152216c1c9884c830b15842b18185117a107407d88fe830b169c5d64083880a020c130818484d312f42e241e995de11ca0c2c1dd0ac2158c52c81e9030a169c20284cd099617bc730876f114e16e42e0831510ce0b445ba82e083d3061404181dd0ac629645d785d50ba6)) (q (ReplayFast.packedGroup 6 0x16ec052801300de12f473b400982b6002405880af04060d743e58b6306b21fa41a180b10026009410b820117f2088c5f4435d8406056c0048beb0a5a153c05880af004a1f1c5b183590fca0d0c10b8bf88407056c0048beb0162004c03e802505ae0cb4101835d0a5a153c3b3878f042e2f8a1aec013004a01f416b832d04061fe405880a5106e1e4c3b681f5042e0b3417fcb5117c5056e0048beb016202bc0b181950a5a20dc3d9883d02b60bfc741835a85ff1e4c78887690ed9056e05880af06ba056a0cac0b1016615dc0ca419986361ee41a28798832b02c4012821d00fe2ff403e8195180614a441e41638b2a02c4012821d015e01f45bb832f02b61ed441e87cf0a5a0d1c5fc415b95d602c4012821d016601f42bb815b02c6065429687b3068e1f2a0cacbf30aaa300a0b1cc070aaa30aa0adc0b1004a087403f8c25177a2ff465d82ed0f65002605880af00fa00240ad85950b7a2dda0adc009016202bc03e815b0b3e39ec5bb415b801202c4012854705fe151c0048f0d0b8103260b181ac80132fac02d807f00f601c4013801300fa29445758bb70f7e03245d98b8f176a2ef4260842d0012102c5e1841b186a2ee41fe83b480130a5c260831b0d6a1acc0ca865d0c6e0d2c57a815b0102002433140c994a22bac5db85b90a4e01fc0138013085a125c064819907960f241be83db185e0edc4ec8e59101d066603f8bd101d61aa472086b08193149c03d865f0d4a3b3c0cc80c917220c6c0758af48333197c3548e41092e01f45e380eb02260d1c78440c98a4e197c76d842d0332016c03882970fae3b7c0648bc915c22d6a5dbc52700fe30945e68bb70faf064c07584970fae197a787c07d1e1d3c4603e833306553c3e198832a9e1301f45e38bb501e3197c0788af497d72fac7844f0d816202bc03e82f716ed2fae2dc85c1062a02c4012821517f6004c5f54f0b987614ac5fd4f098162004c012821717f62fae111820117d530d605980b1058a15da604c07d181201fc61a8c3b0aaa321c41e4f0786662a62291c565075e148a705c28701aa3aa26fecdfd1c1a0fa47054ee984e23ba2184c12706113c064b481ed116d3bfe0f881eb120d09de13b81fc9df316241704ef58bfa1bd2779c6a30d91042e0858810837b06f427a4eaf9d5e1442778c4f915c5322e2da8c8a9d6f3ae4003857e9c2f363467b82ed1b9526e64dc8e168e330cec38c4d81849a0cb235bc0170d6d0bfe17f82149abb159428f4d53841a3ada2a4cbbb0a922fba5ddcbbb044a08846ae4bbb9aa608ac6c045d180aa2eea06cc5d10b9a0a0406c4bbb80ae016c5dd4eef805a009400f8017066a2ba2776c5c709a61762469c5d30bae0a12068c04101a122be46981f1115d3b9e028847c9dcb0d1c16a831e9dc3059c0b08c669daf37242968d8293a7274c1a38990855b0ab412c4eb18b6a08347584e11886a0c726accd591aca36e410f8d8c9ab3356411682231af535666ac82271a9d369e1ce85109b4b169c2674d9d9976369470285311c2132ee65d8d9d0a52369a65dc52d0a56381a656ccad18b1329e6538c4c99731b64659c01900dd32be62e8caf02c632ea656ccb902c632b2653cca702c632ca456c8ad123a07ac46348ad83e207b44564ed5868e2b0a3d7c7af01813b4e1128c9283b7086c10b82fd03b53b46075810e9d9b03ac0ac4ecb892e337214dc29b0c8119a61f886689d9300c403444af89ae12ba761c0151d850c8616a832098d301dc03a8c689d8700ac1da4ec1808a08040fd8ebf8aca1472154c1d70552085275dc439071a028a22dc0e307f201ba0a8c56302a110ae76c842b08b638da75cc2b104351fee15887fa9697084c0fd46d78b8e2d2a273c4e702b23b3c36b472b8bda1caa74dc3371ead2b7e2d28ade8ccf16c43334e5f8982345a719c5310a563762688c03301d2058406581591d3601a2576c19b091a38da543c42d16612046213837f07852016074818b02b11eae27581911601188601986208d5f066c35745398a721eac17947ed9e462bb43c847ab892a111a3d1c7a30f5612f468847d78d52390408747a38b7e20142c98a870f451d7e3af82f90d2e389a3d1ce5f0f46126402f805d1c6605144028593003a004475d81088f47397c3eb87ab016e02d403180611d7216ec2dc835b0f4620441a280210fda12f46f48d950a5a37ca3ebc7ab09c61f5a75ec0fb15f93aee26983cc9d73138c3d54eb785aa0bba72fce5f0f5520163d584e309c2201272fcbcf1a2300843f6c4e30fd912ce2598d8a905f136c72f43a987522d9a3d1c4e30f45000e001810e901732dc6888e548fe3125c6c3430b80c2017c2cf859106151f7e3b585368f5739f401087f10ce23adc3ef87ab101602dc05a806300c2017c2dc835b105e0d146c8849719d93ade0108bcf0fe13ac616a834105dd3aae2b182c70afd1bf601c86fc99af136c66b4743818e1d0a0fbc56503ed0eee26983ba961b16ec18a8b0c8be3015c2f84ea5831a38da446ce6d00790d9e26784cb0d2e398444683669d4716942674c3780a20eca618caf7186230dc61f4aef8b26165407b46f3866a01f405780b10de62bba068c0d11df53a8628283a70a3937366e685249d3f0d0c4924a05940615a45024e9b9d9e180a29ec53d0b453a66219844c9d2f0f4401a41f78a0e07dc28f4e9583be) (ReplayFast.packedGroup 6 0xac00a87e888270bb4626880f0429102e015868c821b10d40158e4507f22e3408683fb919631421e3c83b1719043607a8c4501ca0f1c15382a3054a0a846308c4d18aa313c62f852b163a193c316810c878f008c06f84c2863700a41fd431185d20862147c7c318a103d607a831118a20a8c14743118f7225d214bc4bf083103d607a828f989a20ec18d4259803a008c06f80c31e39094e12c8b3304a503d63ee80f4828f038c06e8c5104622e3207ac02904290296147828b0052085414780a518c20a7c0a340a5886e0a3c145801d004600a406f80c101ea0964627829718aa029446040f580460a2c00e828f005600540148aaf14ee03d410b829d8a7614f207ac02b06320a3c14580e501ea119c6228419188e316c2bb85270a7e03c462c428f989a007414e8c6101be10dc1474113853a125c298811285ef0a9c78e4211819601a20c4c223044e312c15f8c5081bf037c62680a905ee2e343e38c4918be088c6298c4b0282073c0948c5d07f20c446228c590d52390406f8c4d0f1e0624108431b8f722e32188cc5f05ee2e3406f8c4d07b610041fc83ff18ba316462b852d09160f1a17bcc5f01be084e1148c4c84230bb462a41d7819e033462487c7171906260c481a3188a233c34941478f96315206fc147188a1ee406f4147828e075c06f4147817608540e88c4b028e317c116870c828f02ec10a80a901be086c630814714c9075e0eb821318be0844628822d1896011410085030815075e3e38c49015202ec55d82170436312c1748c5f045a314c628814106220b3462e81d718b2123c3c7862f0d5a1f942bd842f18c1037e62f8b8d031202ec557822f0462312c6298c510f020bec17b82f505d20bf46228c551302312406f8c47119e09bc2098c4f0c4e0c6c7678af502ba178462d84bf087631824ecc3f705810f2624b83c893032e3462a8a6518c208bc62589d913023162532c5e118a9276605d853f15752606065818907ce125c2168001053e0a44630870d8af631421fdc2e90429051e0e882af005a009400b87c700de260462c83fb079e317c387814703ae1c3441b4981802e01bc1ed8c61042600a4293842f13020f244ec89d1188927663548e410f8e31240c688cf021d274e2208ad8930300a44c089d183460462108cc5305ee31542bd8210917f0fe46598e24901f0ac4108c5e118c1044e1088eb502250c060c6818f188a0c0462a40a598be02b405480ab014a27445c688bf101d27461178c5e9303125c6224975971a232e1188c5e9183314c76e8c4a917f017406d80c0917301dc14b8ede851f0a3c14a8c5116a6313a41ec42d18b120ee1148c5e8e4b0e341ea438b871620ea22dc3350e49075e0eb81d104fe005c22d48379896203e1168c509013036c628822d18bd0fee1fd87e99c8a02b403747e596621c8c62b47dd85f6314a3ebc8b900dd1f3e114822f189a1e0462547cb85ee314a3e3c13b18a51f0e1138c5e8f7f050462947b98252314a20ecb09100610723dac231045635c23d9c7b1131e0d1c4e847b1868a0d0c4bf47af93a60d141a189808f4f22fc460834711951e664c68347139d1e4e1be88308f1f063424781108eeb012408443b980a60ee23b6c05102111da608a80f68ecf2afc55e82868e9b002c1e147498e7635946c68221183d1cee39d822904462f9a39dcd4f045e2fda39ac7350e762e641138b968e7708a41188c8e8e6b32547698b9e83632aac0d846b596062d3c5f046b383aa07f234fc22304522fc232fc65f1a5a08a45eb465f845e088c5ec45f786860d144be4549969215245d88225198d15262fb822717490bfe2a4865f0a1e0bfa331c34512e9197e2a4822d045e088c5fa465d8b5e1a7a31bc0db0707011c037414981f62962059c149195d002600480b3004e0e0c05145f7845208c465f43838166009c0048e4506bb16e433841998b4a2c6200dc5950b3e1502004c01b001102c657d8ca480e331dc68381651961006e73e801b015e02cc05280b10f5e0d74009802506b601c478882cd03f6143a038c07f00e21dd41c184d1014a02cc338844c80e30d7400d80af0166029405887af04520d6c03f807d00e234546bc8d7709821f0c3ee83410f4d01c61ae801b015e02cc05280b10f5e08a4575835b0f7e015403f807b00e2066468e8d1b18ce338c68c842907ce031424b82970bee20420cccaeb06ba02c4057835b0452006c05980a50f5e01fc0cc8d9319da3644260849710110d765b18735015e02c45b1807d06ba3c3a287c229046208bc6a643cb880e19bc34b8c05185a0c6c1b1435985ae39aa10ec52d1875002673e8008832b01f453241638af6363a0adc16518f100260048359001208741e580b30162056c0b18577032a30220adc07b0b7e17043388139027e03bc5b5815a87970f2c2b280a50026009403784bd0ce22a7c2c8840b8e463b021e5c0b1014a004c0378bcf05990ede5b88cac86bb2f4c5bb421d801202cc05883590aee15842bf4195816202cc2bb8025043a06547854359816215841ac41958a5a06521acc5030b72151c3c08b5682b71d342a8873a801300240ad80b3016202bc00d80a50046004c03e806f0f5e19c425e8bcf023216542dc85c506b60cbc09a813b06b2153c03d80ef0e9a1f2c76a87b286b301ec07787b10e922b143e342039896143c62b415b8012))))) (q (q (q (ReplayFast.packedGroup 6 0x122c2468cf88a2b153c28a43c987920d923ebc39f0f1d0c861908ad31d6109ae2d2826a8f9f035c28447c78f8e14723e5c02b003204223e3c9e303f2149221fc43f06861f1a3b6ce510ed91f1e1a3885e86830d141a1890e86430d0419045f192d221640d48936820f058471341038206041c01740c983160322070c0e10be11f0e0c58d1085fb00dc17e450f8a1e2eea06cc5c901b108961128ab68e1b0fdc3864203862a080a06dc0db0fad1efe0628ec882a30b1c0a847b989162a1a3c9c1611009004e01380128e2f158c38b42dd80e631a206bc0d7103d093e16e824e8f1f169c58247618ac63a12379c5a71c71004e00986f28e2f0cdc716470d886a1062385ca3709c629022eec5dd1c6d1b9e0fe820103a6234a064c0c701911abe0c98ed08d570f7c3c9469f8b261b9a151c5910b3e165c15142af855e086a2a0c54112d90c7e18f82888c3706a430d4693896a16fa348c5630e311a3632582ee8cfb16d46a9464f8cd21512321c5b9190e2cfc5ab82b10f0118b65868118837b13640de462189f2322a2f8c437014915061fd895509760b144b98b0d124211144a4853f12e2257c2b0849d041a154475b8da887f712ec26b84f507f639640988b7a8a7f16942a684f91c76369a29ec551041a3682089c337022514ee0428e1b04d9148619a86d68a2316942d38a328a130a2413f8333055910ee03b8ec4883313cc186441390462e9a205c2a904360abc19343fb895a17121e7c4f903ad0f2673882ee878f194411a43c583e20d2a1c8c2d50e0d0e2e3268c8a869716a4266858d0bce18c41a5436983ea1b8c337834b9df2144a18fc1fd0402158c799431b831a06b2188c94506070e8449e41df8ac2077a180c42d09d6122c1e18ef30949026e35286030786026c03442fd87d61eac566821085f703a431042f79aa63bd464542f18ab62b9418f42ed857238a419340c3866e030a153c0490cf90a8e38b83608543195c4c441cd83e20734173428f8ac61c2a13ec6430a2509662d48e208427084c6d58d730442310a109c69f180608bc6aa4203897a16ec2e141d7874214420e6caff0a290626199828082ff29bc2718a80828f0cc41ba4113858e0dca088c0fb168e11ca086c26502fe0b8207ac48d05e103c611f8ee481bf0d1458440c38ac63bb2052c2b3156501b65f28eac803b007403680e318a1007600e806d80da25d200ecc5118be007429380c2803b01b45c6801d00c2084a00ec00900da2e3400e80df155e08a41178c4d1896314c56c8ac703a20bf417d842505ea02941c58c57086a1c8462c40c380da2e34114822f189a2af4625406d81be017462f80090186318403680dd01e231441538573018103c606e80c318c2317c004805d01be10dc078406d98be03d40618c610012017406f810d00da3142086c7c3189903d60618c6118be002402e80df05622aec62588091e3903c606082b10875030e62f80c30a4e14a462c80e581ba22fa061c0c318b210bc62f872318ae0f7c1be83c50d56193c07280f1189a03d406e800900ba037c3e18c510f7231141768c55054a110406040f581ba317c02e80df163a089c6278c5108822cb2078c0f102d603940618c59085e317c3918c5707be0df41e286ad01ba016c00487c71892037c55f8c4f053203d4180834b03ae274c62840f598be001c5d5883681e3030c62c842f18be1c8c62b83df06fa0f1476d805b0ace00243e38c4900ba007406f854501e201140e8802f0a12150418185bd188a2b1c15488e9031a31446278c5503ae22e2078c5670186151462f80e501ba002406f89d3106d039662f80c318b21c8c62b83df0f7e317406e81cf0406122c51e85211475030e21a8c5f0012017400e80c318a2089c1168c4d189601140e8802f070a0e4476040c398be002406f80db15b231341fc8188814b00240eb8c5101be019406184c318b2032c6248c45014a123c62e813f18a50296622800903ae314406f80650186130c62c83e70136025c07280a5079201842968c4c81cb1aa4720811105d21f3a061cb8d03ae31441518212814b037c061800903ae314417b8c610986030462c8433014a0dfc62d40a587ce20c2036c0e305ed0076623806d18b203d462280a500ea007462881d7085a2ae200ec0e518c2007401180df054e2b74072843718c103960868c4d051e03940368c59021a313407a8c4505420a946278c5503960bb408940e580da31640868c4d0a6203d462280e5003a008c06f827d039a030c0eb814701823144176843318aa314c62d83690d2203c20e6c10d189a0a3c07a8c45021a313412c8c5305da315413e80df03990966036825918b109f60368c59085e0434626853101ea31140c98075014a039417485f1028f01b462c80f5188a039400e802301be030c06084330ec2316a086c029021a051c0eb827d18a1051e086831b00520c440a3431b80da20f2086c10d18bd0966217814781ea311403a819301ca02942f8410d80da03d400e802301be04341588259084a051c060425981ea01b408682b104b231140c9807518b2015c05280e50702390418d86ae821b2bbc00d85410b3a03da036c10d189a01b41e3410d80da2e3408682e9005210341fd406d821a0ba407a8c45005201b42098c5480db1064205801d0046037c1e7806d18be030415282af18a210ee1138c4c8833) (q (ReplayFast.packedGroup 6 0x16cc3c74a0987422bea0dfcb65037e28224f1c0bb13c52c56640854086eb3acc1ba4b0f8b1e1762584c02d18dd2c16649853119352c0e6f585311b2d20d627c8834911f138c44740f58cf203d257fc4bf1c952bee1ce8a348fbf13e43ef46218a9e18821e0c5b30781233e4678e8084c317541304af78b4a3aba215c05708551e8e2b287a294130b1c5044af5815e00422d0c5a90b412bce00b821895e3059c66c4aeb86721b5a4e2c4d313892ba621b82b895cf15945b085970a3d17761508663077e1eba183c19b0bb9099e1338307161117962f28af295cb133c33d8eb08fbf16d4106854f0fbe1c7a155c56301560b0c1558a7695c7087c1774ae183da2aca36ec45109361b7256ec3a11de10f260d483c895b3038c2264ad3877e14f23ccc1190289029e09f8141014d0c860a983208d07169434145f78bee1e62563cd3d14392b162d28ef0957b378c1f18de495770f7c6e34ab99be60f7c6f4483b887e198c150883b0f5d2ade05f8cca8ed737dc6f683e7185514ce27c85330ed6144a346c52b0a5236421cbc5930b220e5a32bc5b10bc61a3439442a185420d1c32b89ca9393382c140497793920d0c1a28976956b2f6c1b545559bde36bc2aa8df49567169466a4aaf801237e254cc5c71d250ede5b583e5076d01c60388b6a8a93130461e415b98622bdc5c18a98814f029c2a4407180e208840ad40e181c22d92555c4d71c8d2a5654a852b0a5a376a54acd870a52363a10ec21d17f614a460140e195ce038210ec52b0439203e555880f07c22a520abc26f02ad15662ac8af2955730f4605855518852a6657b8b7e88c716742c98462952b383470285551b651f5e27d87d6952702fc7814a839bb6363c2968de0838b194411b4107838a041c79144718b0e11c2143c07d00f60a1a443cb1b17ed21f627e85691915119e443888b077e21f2229c45308cd15ae0f88614878313f42b583c10a6524861df8dd88ed30d841c7847c85bf0b7c3b448b98b922482273c075117103d62d780f4885703b421543678b520d9a17bc5b505ed093e0cb84e6804b009412748358b5220d23ceca830f39119e2338a06822b04546a84a09866e158c50481508e6b0ccc01580150e692a1e1998b9c82b7329c770815b1a1105fe0bf84e118e503de16f80f688c72d642314a8185a2052253bca0905010a160f588e081a7034c1424a6587c6308a520c1d103f51f3e33686791ca911d628d8474830f0cec5b0404f8096013c0c343af8a062cfc1c2843c85b30e9c28183af05b11e8e0fb87cf0a491c6600487190f4614723cac9750586271a10bc2171bae1e5223ac4750b4528e66198e7e94131a3c14241d58b3e075428f49f996ca0024070ceab01c2044a3bfc4090efd0046008836a93c702f42bb45178f4a145a128c02d04a1274e0218cc4939b00641e942d988c20b624e3c441089203024c4c5630afd26162ea857e93033b9c23f4147869a051a3dacc3f1d0e1ed42068dc291c7225c472467791c619da4bac5d30afd1c2e38584e109ca28e24b9ca4709c628ea4b8c9ff09c627f24b6c99709c626524afc4e1148d198e33189850cc60d1c4e349558b4a2b8a3c4c7890836157a4a4c89713312486348803c8bcb1b842f28cc891a72a54521489f815638ba3fbc1eb03da2512232c1ed0e3e0aec375862511a5004600884648207004408147c780221f1a070c01101c117a600885e8814b004405247f580223c1a16cc01105b11e8e00889e28f3b0044574477d802229da39ac0111531142e008850a8e33004457846cf80222cb234fc0111399030600880c0805f0044017446180221182231c01108c5197e18b83788bf73b2c65145a183e213e4168883518f9166e57f871e89db102444f41d783ae1b3c685405d8bf613b2008c011062e01743d141c181f6131a02ec4bb00b9017e5488efa80bb004402f805d0382052a210c4d31525060672c84ad0b262e8205bc65f1a622f841108d38814f1ad40b3873480c7159438c40619bee36642968dec804306041b880ee803f0cec140401180c60c542cd80210efa02dc053806100ba004400f82ff162a10840f887f50a0e3732210c0210b361e74030805d003e0bfc15a877d072a168200fc0210f3a1df416885a10022007c0f182010c2a2d0433687f7061719e4560430589f2073205acea70d5d018e030805f00c61a7c18584210609018e4a480b7016a0d6c2d0806300c200843ce8345124217042dc8ed70fed252671887a29243018402f8e1691d3125c68247d190b233ea2d0c7d10b3711143d1401b8b3e16542cd85a10a8e2c8c00d42d585aa0b4c48d48d38a9e3852467c5910b2612c44fc45078ac212d454f41d18a0e074428f44f785a619bc203870703c613dc732489f961e156644f855881633bfc780407180e202c2465c89909ca2242130c5d304c22c52188c31107362542038c07102ce058463248c1956a355a45fcc9702ce34fa45cc07300f231c242fc333064d121626b848490b3125c2468de888cf1164504446588ce1194017483d9a96351c2988d388f430c542dd87a090770efc1db40f788ce03da41bc48d0d5d207e4cb89bd077e26aa28ac4f903e21452407ce031b6215546ff48099ac2088c6c248058322066c67347e99bc238cc6c647e58196031463f47c78aca1f1c0fb8af084fb0aec0f6827c8fbb) (ReplayFast.packedGroup 6 0x2d46c5417982660f6c1fb8d8702f204cc1fb87f0816b33ac2468ceb1b1204cc1ed80b507f205e46c340b599d6362409983db17ee02d40b78601159614020b7cbf70f7e06c43a48f2b192102d60878d85006e04cc1ed841b192205bc69a8d17016a0842087c13307b60ff41f88d8b1b0e043c675848f1c2636240bcc8110d5205367208500821f384c6c4813307e2361c1ff8bf707fa362c1ed810f01ae3244245810a821f04cc08d8d3507e2361c6c483ff17ee0ff46c583db02be122c2ad87aa80171a8c56583c30016043a099c14d02f204cc69a417982f2053409b8533020a1f2c0908ceb0db2361c3de8497003905e60d380e3167614d40bc817b051e176229ac5331b0a3244071841b18661c042f48d88840b0b443e78afc829b362c2998d8501c614d469a84eb040a0b146c38361063a170c00c80bd0b7601bc0a64535825e046c5fb8ceb07d6123400e453381c6014429a8d870aea362c24585328aeb04dc5fb812119d614d46c38d8d092e0f9c00e455b9d8e2042299c01d07ca14ca29ac10500a21aea0a5c38302950eee08e8bf6820b14d46c283bb1b12038c08286f70967106c64843bb81c610cc22684b30a6a12641dd84148ab33bcc253453588f21712299c06f17ed144e1f2810a8a031abc68b426387ca123c085c10b0f7d097e3348d86809f097c1318d75009e353a254c12f1a6911c63e18d16887b046c6754413897e2c921f6c12b19d50e061f38d8c85f30fb46c642f187de363215bc41b1b090ace300874d024233aa112c41b1b11038e0718d7b01ba08945fb41d183a21402158ccbd1762088466342978b521632142ceab086e38a2133c61708e1091e2d484ca84870d0c133423b81961a9a10ac7dd0fa1081624583dd0f72079e35485cf0951036614b8158814b18442148079018e1d0c1c081ab03ce08ec15b8e1c803f158c00f408d8b4a2c62006c019004e00b42e4800d015a08540e380590c5600d4123808d06aa3a44549820500f2090c1af8b7901b23a2c12d8ef7056602943878adb1dfa10a42fa42158b9a103478a8214815b172403780ad1d1e2a620a3c5bb0626051c73a427d89c60072104ce8b020f140c2dc843d0f0202fc1588e45190d03c61068897057626e200ec93f04fa238408389fd01e228f40f5801d13ae101c336867903122d8c4ca4189868e19f200ec27d11c207ac0c4887f020e27f41048a3b0ac203c451e85c906622d8c4ca8eb7041a0a1417888e110fe0244042801d08263212178ceed0da21c2a142c10713fa03ec4258a2e84fb041c12e89fc8313041c4fe818904bb0c5c0704189841228ec08389fd16c62654168856101e228f44708a3f111a13f42b489d7047e0d1c178410781e228f413e810716ba0622083c0f10cba041c12e85e30e4e1be40788a3d147e13f42ad425d868a062673e8994820f041c4eb80f10cba082451d82390312150c19f8345132a0b5c42f8284831308e40f182b504ba23842b28188820f03c432e820914760b4c1a185131952178c0f187270e5a0be431f81071a6624ec43f8239056a09744708565003d144e0788a3d04fb15a451f420983e208244eb80f1147a13e420382378ce6179c2a7851284130c64078865d147a13e451f856903e2153c28985e50ab214cc37086eb047220442ef86250d4a1ab443e85351dd618244ca820b04121fe450889fd057609f43df823683330b5c42f40f181e228ec3278a3f0aea158c2d28567127e132c0cc8e61081228dc0f88b6d18d6275c4e28a2e8aeb03c451d864f0ace238449f81f514a226545ae8ac913f903c649f85030aea23842b28d5d03ee14740f181f901e21fbc16c881b13ad0b662de85c905b20b5c389457581e2096c591457390263872078c64f0aea2e2c07881f7042a118e2dc83ae81e3265432785b1147e159c470846313ae03c41a3868488c702e45c58053163e172405c8b8b00a6193c2b085730a061fbc750877d1c8a118c2dc85a28c9f294449f8b831716158405c805303c62e1c7558a410c9d2e1e4ca89fd08460e525c1c93f132a28ec5bfc1f10b152dee24584971a052dde2d285a912892dc625a82c4820f18fc3188633020d1fd60fc87f496d73a7c4964b5b877e2d2a5acc77d065d2d4e2b082f496a3309c6f982311b752d2e5a58b4f1872089c5fd4b4f84622e6a5a5cdc1182208a46bf4b2d965a36fa5a4cd9f091a33ba17accb517b50a766de829d046208a46be429d981e089c5fc40d39d360cdc06941db8562076c14e82f500352d1e02d8079084e3b7a5a0cd3b044e34da59fc8f103d6254212ac03d04a907fe60d84c11795013e59f84d91882172419a8aa903fe06ec027415b86c2056a59fc03d188129de53b83df07da2f7a598c355006927be2d489ee8e9b2b2c3518497085a1d343584b2d891a122c67a42678576099a53bcd4307ce2f72187c5c906aa00d420281b70bba0c3a534ca6917b521ee7398b328a7721ec240443b885a361a14ac2bb0a75072e0e582950875148e55f8e2b064d040e23e83a7020511862ce852308c1034e0698a76964716f45c580b9075e014c5a5493d8b4e16a449e42a385463a3428e44a189422e1a58ec4e114852c662d385a912a12bee0f881ed11612b760f88c80916b11b42c38954869b07c40f688b48613169456e414785ae0d341848146956707d4559478f88a2))) (q (q (ReplayFast.packedGroup 6 0x846c48429012e03241ed80690c02002403e8d8680130f6c01b8cc101c60fdc21a8d8b1b1a2bb40048ceb00be0302064c08f1b0a0be40478065051600dc6c281a701c603246c384350db2009c060805f0285032601b8cc1007e026403486010042362421483bd00fb1c843a68ceb019235ec2bd8a951b19017e0108d891cbe0592007c099011e36140078bf700be0be400e405f806e33040478d85007e00846c4842907b601a430086070d46173c3768d8707ee362c27588d8801f00dc6608041001e33ac0648d7b00be35d414c816280bf003c67580c91af60a2c0478d85006e330403e857b1b1e0a7c6c181a30986361c06c805f0256362a06cc0371982057c0b38ee9192103260718291051a0a4c6c18d751b1e01f40da400f804236240478d85006e3304752809717ee003c6488b1b006e330407380211b1210a41ed83f901e6361a04bce410c0e026404781331b09023e047872317ee36341f3825e811f345c0478d8b0042362401b8cc101d213043e1879317ee18d476c812b19d61ac412f408f811e064401b8cc109d603ac0198211159a2c02047c0371982057c0b380d7192101fe1f18d8c808303a468b402180fe34d402089d9004101fe0478d850082038c59d810f192210cc38684191b0e100402d8bf71b1a01fc14580c91b1e2c8454a86ab085e05ac390809701b1032621985790cd6032206ccbf71db63b7c0668d7b0de21cea03fc041086610641ed870d1b0e023c6c2807f006e330407181550876345c675849701d20364358410f8082023c09e811c81e71ac424b80d98c5e1ab4376408f8082052c21983fd025d010601b80f31922043c020811b011e36141fa8158811f05c40af811b071a10e468b8197006e33040748d8b0d42187c04780d882e303cc648810f0082038c754411b81e63244087804101c63aa46c58d87021e00dc6608d1701d2057c02f811a821f03cc6488d8b080a2cec5fb810f019a032c6bd8d3519c2361c1f2817102ee05d43824171891600dc66080d71b0a11ac2ac87b881e705c40798d3482e310140b88725006e05e408dc11b1b0905e66c5812319d6361c01b8cc102e72bb472187b881e710140b880371982362c063819102ce13ac0d6811b0c8e361476d87b901e505c65fb80c5021f043c6c44165806e33040cf84711a69043e01b8cc117ee00cc0718433021e11341ed80690c021a8c7098d8b1b0a1ee46708d86821f10cc5fb88ff1b1600dc66080331b0a0fac03486010d461ee40878d8682b30e1c5d18e4a82970fcc160412f8042106469a411d806e330468b816517ee03140748d8505f6362c4ec87bd0f7e1804047819702b212fc20a40a599d6003c15b8ceb0cd21fc201cc0e30d961fc2007c18d006e3304073805702ce00e403c8b391d4a189c76c8e411d3a191c07f80fd083611a46c2804707fe0ecc1bd80a5001d03264e68ea88043361c0d380371982345c0748161031600845fb80330196032432386450c0a3b3c034815902121ef2064c1a71b0e00845fb80cb006e33040198d170316058421980e3035a13a422683db07fa01a43e18d850c02137c351843b0dd9008668b8433006e038c200844d09de0324648804100423aa208dc387008e0ffc5b74109897e1042079c7251b0d032601b8cc1007201cc216805b09d203a40cb816501e6362c2798d35018e032430686a70c8a096c1458ecf02b206cc25f8319047a0f441288d7481e700dc66080e9085a122c12784bf0822361402fc7b918261a82027c0e70d610126245849707da362a01bc0f31b0e10d40848e4501e6361c02f80370092013c1c783250f950426222804e81e7038c02486f719220ef40848ceb087603ca084c0371b16017c6c283dd023a2fdc3df86010d461ee2079c0371b16017c6c283dd009e13a424781e70dd902d6245851280bf19a46c380371b161c8c5fb83e5006e1c8c5fb804901ae32443348d8700a2362c3df86010c0e2b2c2e7805f08d204240798ceb1a2e123c357405f806e362c02784e90916129201bc03700be02d436d8d84816b02d46488225006e017c16040b581c6012437b403780be012401b8d8508f21db201bc04f09e634d409b8bf70196361c1f08037056601a202fc4b9009d012659d804f016a3244071804900bd03ae3918bf6816b345c0978d3502362fdc05a8d85009e13a406486470c0a3b643df83db01d60bc46c540eb88f230dc090838519d6361c07586b0825f02d46c2815f009e345c21e819309e6362c41b86271d9e3b3425f84c10822362208dc0b51b0a038c09b83ff023a04bc0a540b5816a031406384a917ed02d602780b51b16046c675813702be13a45fb84f31a6a0c6c323814d8c0a04ce7a48d8c823705e405ac0b519d60eec68b804f09d20fac3df86070b96032408d8d34816b02d42478d87009e106c6c4810f888a0b0205ac14d0d521ee46c3841b19c23622027c0b5009e34d40b98171025e2cec38281b0809f36340bd8c91016a057c0878d8502660f6c1478d8706fa0bf46c5813717ee1efc32d860104b61a8c4188d8f0af6013c6bd42fd89321712147c15f07ee0fe46c582fd17ed05ee14780b4820b28642a78a16816b041405a87cb17b505e60908d8a816b05e46488105016a05ec0bc8c91051f012443486bd16761b120bdc0f30ee905e608782251b0902d66758d8902f2) (ReplayFast.packedGroup 6 0x17e089816100bd044e0b0897d125627cc08989e5009211442d089f10ac23adc4f2816112fa083449581430b4227c425e8bcf153e273c2fb835503c6199c2468d9482cb03ec02441618406050e0b0814313e6055673e814c8287276c2a8852702c215840aa81430092276c73e89e51c2212741df8e091bb2050461c8eb7169e0c54495897d14b618520aac92b02aa078c0b281610ac2050c19d8e890a4a01366e6804d0ec1055649581430092276c0aa849d13c905560b881e302de05520b8c56102c105be0b089db16ae15444f941558286012443680fb03c605840b78b5702a905be0b0856502cb07ac4684155828601244ed839b028601240aa81e9062a330a0a1c1610ac23a8473e81430225058e0f882bb06d207120b0c9db13e20e7449581610aa607c428c86e90c2e1e844f28e53009105864ed89f1125625f40acc39d0aa607c45c0856a822727cc0ac89f1022624aa0acc9f312fa158446789db054627941df81579d6e14f20aac9f313b6374c4f28e8d12410536162814b8ac22e2c32183f3070a050a02fc5b912fa0b143388499096a27944ed892b009216dc4fa8cc308a21f5c4f8856100bd050e0838b56822725f42da820d198604cc33d811305dd04ce337856a822725f419f85f702660c5c0894133925623442cd856a825f2c1464f411d9a8e35141f08be0811f111404784d10ac2043c5a98376823737c467e8c29193237ac1318df2821f117c1c4410b8ad221f43958cb681fb10a42188e0681e72a1c2bf40eb81d6032c0628c8281d72014075849701ce326c6a38d6d02ce06b430686470c461c42075cce90442085c67940e987360072071c561016716445d6408f897615840478a9b0133397428f408f8ac22a6c28e809909ea135c22283b3070a39445948dcd0896136475482f501c60b142e285bf161a085c18b876d0b2a07ec737862d13a202ec4f18b3304a603a4059843f011e1dac6f985551b2a14ac45540e9803a198c56184e5110102ce1db80b281c7111404c856101c6147c59e85970b3e164402384af0e25038e2228045089601ba06cc223172d03366468c9304422e7a064c5690a8102964d38953112e23ca04dc23f0485026604c856101361474222844309e613c433482c50b8a16fc09d858f0b762c3c1b780c90afe0ae471487fb014a049441480cd0f5e0a845ad8662819b08545a8808f003902962ca80a4819316540ab827506da02960dd832f0679026e2c884f30b7d02662b084bb153d025e2d68542811f023c1f783e51bd5023e5328c2880ff2a543f4407d893216fa02dc1d313d5014e10680088097014c1da84b1077101065b18040809339f4020c04111de268c02d833700fa393403f8a61129e07c4163856300960a04154804880ff268c03e8e4d008223bc02d8317001207dc10c407d9592016a02fcaf916ae190c02986ba80b7268c02d8a6116fe253a02dc07d03c6016c02088ef00fa078c0fb856315f216e402f8671081a0eba03ec04111de158c4d18b571cca2cf45318eb70b2219c45188e8d15a6294a02fc9a31416010447785630afe159c5ae894e80b7282c53189a3129e0b4430a830b0cd9012e32f804111de012c0a3831313be0dcc19f894f0372101c3368f050dca08e40df404b934639345d58049862e002201cc5b9017200e410440419cfa268c37f894e807f0aec1a28542807316fc2b080b91716140c1d683f31482151a01bc34b162900ce0198037188608ac6b94037846208b45f840339b8a30541178d5e804300cc7198a82801f3b5c6e5400b96823502004c00900723612004c03f07b600cc5fb80091a6a2cec6c6822f1a9e002c30187bf02de32440d8804b001d002e01b8cc10016362c0198bf7004236246c6822f1a9e038c74e841b19221a3c0af80410d41002e01f83f7001500fe005803f1c8a006401c8d85004236240718b3b083601f4648403f886a002a01cc669001500ce3918d850042362400583f9163612ca005c0091a6a002c09180091a6a2fdc0198d8707ca00e46c54033806e3304019804902be00fc0108d891b0e0dfc02d80091a6a01e459d810b1022026c64886ad1d3a182468b8c0d01d2033420b80fd1af607943358d4f009609ea024c03f001234d400580211b12361c01b8cc102462fdc0938d8b0a260f94648881101ae1aa46c285cf08d6129a01fcd8700be002469a8039824e002e01b8cc119d6039c0108d891b0e109c01c8d850836324400587bd01e5002e01b8cc101ce00846c48427001234d4141813d02be345c6c5819307ba123c350800b0c3d00e66758d87007e32440cd80091a6a00e45fb813d1b16123c01b8cc10042362471b862f0d5a01fc40840398042362401c82631b1500e60108d89001234d41fe84f300720e04085403f801234d459d80d71b6e05dc553400f84f619aa004c1910042362401b8cc1011e361401f8009001e01241ed840107ee2fdc6c380cb00d218145a3407d90d21b2c754837113510126004808f1b0a00846c48429032201e403e8c91012e01245fb8055029a3b7a04bc0cb110d01f60478d8500420892024c00f0042362458d8c9102560292007cd8b011e36140108d89006e330468b80e902c213043508b930f250026071800f00122fdc03e80491972361a03ec3f90802361c02fc48b1b15002604c828b006e33040478d85007e)) (q (ReplayFast.packedGroup 6 0x1e403b87e11032017c0248b17064503a603a80771e0a13843ed83230f8101063b8804103be03a4271880681d31d4425a84bd093201d403c84e50ffa03a435f41df8082073640c84e51019010603a80730ea2073401c84bd096a20343f9804109562bac3a289031cce18620e6c1cd03be12ac57581e589c61cfa0efc33109563bb40ef81e509c61ff20f2c751093201d403980fb120618ec36084730f2212f407441df89c61e120e6c1cd00ea01e4039807703be00e402f88330e8a2efc344868b0bde184c5ff8845120605ac416804107b22d8c07541df83be138c3dd41df83be01e403b81e5199a15020f2c07500ee235a0efcb6300ea01e403b88d70a821dcc1a38bcf08ae03ac0b541d389c6205a0e6c33909561b5a0e5c4d50b8e2a9a0e3c86f0e6107162e48b3081a7158c16380d2837f00bc3be8d80837b13e42a78ae081b3138c46540cd819a03645ca82291909036611780d88067084c003803283770aa40038280836b07ac0f88eff115e1fb4478405980b20a6a0d9c3611d1a2caa0c9c1f10325011614480450dcd02b60e38ee3015906b60cc805283470cdc552419f86722b3a0b2c16511450666157800706e5065e48e80fb10cd064e0f588fa8317096c0e5417b9112119c44588610fbe21020bcc6311df105de27c8ab282a7233c0a9417589f215ac0f8823682c303ec0abc1f105ce0734133867482a7023c0ab411d94ee047201fc5b1007d029e09c80a682a312ec0de400d86aa171c0068e9681d715840754107964e25d2079c0c3011e25b2061c0f30a2238e44a281071332030c47140f381e628043d08999068a25cc26b84ad16ee19da079c0c311ca25145bb858d0c622524079814713b9030e07989dd0b92158c0b08a0102a628cc0618aab02a1054e4a28153133203cc4ee81751502220a0bac5631cda25ca0b0c0f313ba0ccc2b185c902c2220c29089a902a1058607989dd06661724552815313320d142d8856302c2291c36885110bfe3c947104161868a2c2c28884d31639054e07989dd14a229342d68a4f0ad2054c19f8b3482a72ddc2ff40f381e625120a8c95f148503ce079874b12e503ce08380f31331041e586897281e7041c500888302a21d7c4d8815301f203cc5c24151834e06a452384bb09ea0b142688a4d0642290a083c317020e101c3368b63133219e41a38b070cfa2932083c10716c6078c163871702a22c6c15483171689041e3fb88e481e712d4469407d85a2162c10f8e54801f09742b2807d001e03ae5c580b90c860e14083407d80be00e433885910b5616e473285f703c601f40758161131903ae203866d0cf219f203ec58b1379003e03e825d0072384400789bd14ea289407584b50a0e078c1aa88590ccd03ae4de8a750b6e0974512805f0aca00e42d4804908a213dc34b872716fa15fc15a893a801f097401c8e1100fa07dc10c80f302ea012400785b30b6a26aa007c05f01d6384400781f7043205dc1aa817b02f21544581417b8b52161c27b867b0cf905e62a882f682ef017c07585a90f521eb44d5881f0aa212742288da11c1213dc105812d028204e409f86ef100a2f042fd8d47137e03ec1e0823a82eb00e402f807d096a141c2df81e30b56101c33686790cfa05864df8569195103ae2d48997003a292452585b50cfa13f433d866f0722101c22881e30a0e012203ec25d0aca01f45a18b6703f2141419f85f702de0ccc3ce407d8cd2097401c8399067e003c0fb82190aca17dc03e8e650a0e2a7c2cf8049093204b425e8141027204fc42f816102e203cc1a289971356154417f81ef0bf62f0413880ea82e326f41a28a2482c32fb40b086c30d8e17b431881710c2a26f20b8c61505c226fc4cb89ab0b0a15442f5407d8bee0ccc1cc833f0aca078c0fc816f10be1e741678595074e012403e8bed11f205862fb878316be2b1c290889081e726344ff8ad31429003e0fb82190aca17142e085950b22399428e81e302c203cc00785f710be05be1378ae90afd03ce1aa8ab706660bb4079400f8012372c00789bd144a089c1ca416187e60a8a0abceab086e0c341428e9a8073024c12e80388127024c4b582c50932055c4a18161009238645d7416181262dc44b5415781260d744b54093812600e43c585510a9e250c4b487c70ce2230401585931569050e19f8198812739f4049894312b20efc48d80390ac6149c7088156812724d4101891b0216150201cc16112d6294404985a5007225a2049c16112d60b1404984b50091024e049805f05aa246c2a0816112d622dc11f895908a216dc01c896909f619543438ee4812705844b5809312d22e2c1cc85610a0602643c580b90b920b1424c85b910461acc745850b08ea113c2368048812700f40b0896b116e215c042850d0b7207b40fe8143073a154c64680931ad505862938541116e05bc4a1855102e215840b0805f047e05d4750836112b20efc6d981df04ad05d62a084fd0092169c2b48ad482c315844a18551007a05820b8c16f128615442a08969016232020b7c54102de25a4058854f190105be4ac85b30a8213f445b88cf0092169c4828451099e17bc70f87270ede0b3c2b4840515aa230411f805f104219c42eb89d482c3250c45b8857010a149c4ac82a3077e024464d41438ce2250a089c1f509f60b4c11f8407099219cc0be85ef0f11) (ReplayFast.packedGroup 6 0x26f2020c04114ae01540f1895d0b52132c73084b50c2a39e44d7404180aa078c4ae8041010e18c41728615135d015602a80c514f2031c6ae85910b81031e0638a57010f021c50c895d00820c5403e89ae818f01540628a79018e225426d833b15cd031e0628a79010e28644ae85a900aa20540fb8d5d1cb629d439e849902fe134c06340c59cfa031203ec34500f903160438a19135e0d144ae80e900fb09642fe807c80ab257402a8a7911fa07d40438a190576021c50c8e7d072a26ba02ac08f11fa015444a8087143239f44d7856101be05fc34b85210cde279c16d895c80ab015473e89ae80ab021c50c8a75035201544ae4087818a0c5c4fc8086818b257453e8771010e031456e8a78818b054c0624087810e25742d48b6911f9031652b8a75010e257419b80c516c2052444a84d509c229ba062c5c702fd021e4ae82d105a626bc0a389e680ab225c4018966806315840aa81b7011e00c433185210e1500c62a883570ac205540db8e111d6e023c0af80018af6103c56c812f00ee096c212819d00aa00c406280870c16040c000829f1b5503f62b08155036e384475b85250a3a0d5c2cb859f0b2217042df81af025a04fc2eb85d1064e2d4c33182a10f5e04741df85510af6103c0c78c390fca03f44078da1031636ca0ddc68d160506de70885611d6e023c0db84d502fe1c2c2a88b030af61daa0dbc1b7035f15840c3870902d103c62758d4080cf06bc033844513f5019e0478a0d0376071c5868a0f130e083449781f10b6a153c12d84f90fa601e409980670ca219ec37782331cd2322c14983490ade03c20e3c08f141a235449781bb141e1c7c3758631112e2c344c341bb90b606be02484e3140d06ae2a78adc82e70b4420e409590c621c44218855012a22520b5c20d0b660b4430a86730cda17b433c853882d3103c2bf40a98152395c6e740d58de2035438d852482ab0afc31b852480b307c44894001800201620a7c0010d9904f600086a682470004215410d8002211a081c0010c8103c600085f481cf2eac0dd40c788c2040c23f40a1873a0c0a04fc4e11b59011658d8044813b3af407d88a4812b1544078408983ee158474a82ad058615fa029c9b500a62a1203cc20d0aa204cc0f883c6809f03740008b1b192e01bc0e78383008635946e98cd100f23764216804f0c1e191c0448ddf025604f467b88051a7e22fc0738497018e1bf43a181ab108e36e412d835f05160b32044c37d08d60f740b9830119ee048c69f407980de006472283831ba62c6c64b843308363772027cedb1db21ee46ef812b009e33da03bcc01187214c46214075951608344dd40739be636541138dba80db153c3e440418b4e1632000c00100821dec73e879b00f21d640398077112e07ac0d7400180f201d43a9806d00f201d4000876310de18ec36080890eaa1e843ad8c630eb9022603c807500da00043b1886f0c76398430a8ebd0ad6078c3ad85070ec9000603a8079012a028404e809f011e1d9458684bb0eaa0b14168816b0ad607c42a7820d0b6a13e4339866d0bce194c2f686790a2a08d429b82f307c2000424a85a080eb01b403a8073011205a4309869d12cd022604481eb00da06a401c808903d607b4047878c81130aec73e806d00ea01cc03b82650cca184c437814f034e043448180890f5a12bc3cf414f82fa1a6c4b3410d857601cc03b826502fa1a6c73e80df0ee501b6036810d1cfa1cca086c06d0e62010439c80790e5e0226168807300ee0aec0f5810c80f3053c03c8089039901e6044807500f201dc0aa808f098a022403c8077171220720aac82709ca205a0a7c08900da053c2708740829f02240a7886f0c3a138414b8786829f022402084e10fb503a62d2858c817f13442ec4089808201d403b808901d202fc3e687eb06461a1c3458e610c2621bc419808f10722db42a040bf811201040a780bf00ea01dc3bb83230ef502fe0a7808900f201dc5df80bf17121f1205fc089029e2efc02087b701d2023c05f805e829f0224074807900ee1a2434585ef0c2621145ff816b038e053c0aa87c4838f01b4020877b038e1e340478038829f16e4020807500e6240c0a787e3100221bc72c882c829f01d403b856516ae078c44e40e980da01d403c80770e6e1d3c07485630d1217bc4228bff0e8e05ac5ab81e3113a1cc2074c06d008201d403b873706461ce2044c0890666053c0748aa509a2074c41940e9866603a4036814f00ea01cc55284d109a61d140248599007103a603681e5017f01e403b886f0c7a18742f780be81130ccc036804100ea01cc39c85631dda1f542cc877a80db01043a58089007a03a4036807500f20c5469240e980da01d403c835501d2072c3cb83451a4d072e03680e906aa01e41a18b7300ea01dc19186330b1903a63f084e30fb102fe2af85810b1901b6044806d04aa095c05f88f680db022403682dc8113022427380e901120b72074c0e90396160c0ef89e9011201d40398c750bc231b20efc0e9039632aa074c08309ce02260a7833b0ac61a4436b80e90112079c0ef4089829e1a442b1808900ea01e403b80831a3e09cc54f8dcd07fa2d0a0f3c07500f201cc0f38819009220941d086d283cf169403c807309c21b7c3ff41df905a138440e40e98676158c36b814f0d22077c07484e10ffe169c38a41df80ea)))) (q (q (ReplayFast.packedGroup 6 0x162044c0011d46030a042c0870a4e021416880890cf61bbc5608a050c420132044c087010a19bc2b5804c810f16b402e800101862ddc27c854f011202642a08ad5010e17fc11c8142813300041e280c281130004061854f0111018e00080c30a9e018c044c569078a1502031c05d00c60004061854f0b5a0f140008b77007a0cec36b854112820c54044808703722d92044c001018600f473688b9014213b2043cb6b0bfd018e0318085000205d4061406392261504031892d021600042a780c280c700f4293805d0676039c57580630a82244c4a0820d015a20bc49e877e80c7018c042c99d035603ca031c06300b901de29381ac80c70cec29383170359017600080c3037a22c4061805b8a9e0f12027c4f90b5a08342a781890cf619fc1c885ed092214da026c001018500f600080c30ac60134415805b007a24b4458885101d202143148ad6809b17542e685d3154a016c01e892d009a00f4458404d807a150402680c303da00f404d8924809b174c2ea85cd155100f62ea85d30b9a01340278afb0a1a07f42d484cd09960f144f7881b02fa39842a780f905c216241678683074201742be803c80bb0e841cc804f00b6017446f82bb00cd01760c084210e1500f602e8d5b08363224136809111be23340c0803c80bb174c2e68a69086630642dc85bb0149016e02d85d50ba61734564805d154a239c5b1899b0dfe251a030ce61048d01762ea85d30b9a153c026405b8002030c2e985cd03462bec0fe83171ac9013e2ea85cd0ba62a92026caa9018500d60008a5480670504027403199ba04e46ec4023893a307200dc54f03ad003670784c11a550006006884b00022f3c18b80e30b81004e10e8076801b39f40478001001a1c0c2b0814d1d6e00340008e571202398c72784bd0ce203545a98a9f0b223a2c41180990a3a1c2402d8e3502320ffc007802305421ebc6ce80130036122c4744023953e3a2c5ac401b8a6214a46d4812f00ee2dec28940138bc230ec6d182291c19003e10a804103760182006c00d000215842bf8e7d029a10dc0ea82b91c520cba006c0010ac239f40a6800d062e212c5e780b30b81003673e83550ac215fc0e8808f001e19c42c8800d0a39003e2b0857f086e023c018400d87fe0a7406f85f68003023c2b0825d0026003400085970b22140c0c385c101120c54338803318661c0428d835301fa041a000c00d0b2216fc2e0813f011e0974007800d0b2e16442df85c1006a006c26e80130aca17640a081f70a06085c01182c9058609d413c85250cd20ff409c8c331cfa11341a980008047023c12e800d0b2216fc2e080130aca05040fb8503042e0bfc3408e7d097a30cc3808353004500d600685910d2500ce2b2852503ee0cec031804c80371594006859d0035008e2e085bf1cfa029c21f829c801b008c2b2851f001a09d473e857f086e023c07580318e0215da011c5650a3e003413a8ebf0e46004c12e800f03ee0ff416285bf042e16ec1aa80b8801b1594018800d004619c45a987568047043c043400d8062008c04784dd0aca09740118e7d0066004c00685d8806719c40818b0e806315940188b0f0d2500c62b28ebf08ee0b140118013119e11ec0d985bf0b76097406b8eed011e28e441d801304ba0d540478ac311820364019402380263afc01a8e7d0aca097400781f706aa2d4c0e28aa900ba0b1410b8031015e028c01180c50f29037e27182a0818b0d54391857b0173138c150829c81473afc1d282c504ba0d542b28099001e07dc3e387191c7e046403d8c3501462abc391811b0542126c4bb40af815e04543e34031858a00c202ece7d097a052c018cebf0e4609741aa85650a3e023c08382c300621ebc0db40359186335a007c013011e003a019c08f006a00cc007ce7d001d00d612e8565139621c401a81e30a4a2a7c1cc84990222141c033403584ba206c4e5403380660b4c2d4825d0726078c05c8d5d0082164457285c1006a0c5443140358b522c2c18a82a0806700cc2d48013011e017c2b28035093216fc54f85bb03c6132c730861509c625e201ac0330b52004c047805f04ba00d415a805d0e7a096473e843e80bb017402f40358066004c047805f04ba15942bf87a303c600d402ec4e3139500d62d4808f00be1cf41c982d11cfa2172019c013011e017c12e81f70aca213c3bc8923035200cc2d389271d42233c2308929124a127c30d805d056a0cfc5ed857f1b9e00d451c86d901ba2c4c0ed86b48067023c02f8b0b068a39f4487401b956a32d41b5401381be3afc009801b08c6037c2b2851f066600cc0b7832a80670974019801312c22adc047844c8067037c16b832d0aca05bc28f401b866607dc00d821905ae148a00dc56501323afc19981f7006627b415483270f3a0e1400d40338aca026475f81f7032a0b62009c0df1d7e0e942b280990a3e020c19981f704ba004c01987f515ea0aac4e3835906b500ce00980df011e0ea4062401381be159428f83331d7e0e9404c825d00261df43e38e4904e6092c08089c68003033413e80b7086e000401940cd89c60102000c0cd0aa206ec15881670001037e2cf80df1665040e04788cf09b9037e12e80df1cfa2ada06fc5030666167c1768e6b0b22023c2b2857f0d3e19c461940c78666070c43d83510651031626e8828810f2a841b5405589c6) (q (ReplayFast.packedGroup 6 0x1bc0e78b07002e039410c80330012202411183df1ac5007e00580e102821d42005c7231cfa007c2008141160e03942b18eb701ba073c005833316360a242bd85c905d6113455b807f029201ec020402782ca00e200fc0dd0b8a04d439185bf0b26120473e8563058a3adc072800b10520ccc2e4800100ca04a400f801d00de011400c82b50af6020c039844d156e003c013805301fa01f4061804100f2022c30d853f0941022e01c80af14e501f600e82c51d6e01ec1df8a9d1bfa2d24246852b1c1101ee271817080e702fc029802789ca01046ce84090a8202bc53d401f9cfa171416285bf0b2a04d4391859300160ccc73580e50ac61104035801f004e0bb42bf890105be06fa013c5bf058a03943918083072d007e19985951cd60c9c39a824d001b020c1cb802e8017036c20085c50e4616fc73e8563058a0fe42208355000204ec094800b004e2c241cb800d0afe069434f400d8af6198400f400b81b610042e28129027616fc22287230b2604d42408e7d0ac60b1475b83f906aa096c00080e9001a022c2df85ab042a01ec03984eb001501ee0618001007229cc02f81f100f900362b180e901b610042e28129027601ac06e81350e4616fc2c984810b22165473e82c51d6e0fe4220844506aa000403d828306e21b5c1e9805315de069401780c1049207840f1800d021e085406180410a9e29cc2a78073135a042c4ad400d8bee0a844bb87af0f66126c2a7800c81d3036c20085c5025204ec09a83f9088a39f41aa8723058615ec074807b050635444e340e98b7e164c2408563058a3adc1aa825b0002003c045c5f7054225dc3d787b30936153c7008cdf01d2022a06dce7d0e46000406e806f039e2c6c00b801900860f540a1857b01b6054429d814c82a315141aa80330282052454a87ae829b036c2a283550b8a04f40948545001d052e55e83e91571052600e803302822aec6e441438ac614242bf407990c6215403c8892827b007415085dd12ee09143d941399382242c514817312dd04b6433820d114d047658881008237158c18f401f84fe007c141411589c600e2088c54d0039043e69484c11be1033e22f805280db033c149806c821713ac0474107855208641578eee8117022c6814105912603ec52a4103967e03ec5ba410182b6007207ecbdb1a1903d61bb805281e7152c02940eb80a613846da40e985d20e844bb408b9a92022c64e40e3893a007206fc3450ced03665aa8052815f02bc00e40d587360072069cdd109823482062c39d0039030e50d89310002285c06181050789030e27d85b9018607c434140c387420e740338e810039029e1aa800f01270a8426f85f6810f27bc27f88ac810b341c2608d2e80db10c409e405380a60214509806d09c61d2c50e4053814e014c4258c7b0091014e043801d073611a40368339012606e418b837900020ec41638b0703fa0664029834d1ac1029e0a8806c81272d8c0428b0d11ea2872043c001179e080c0438085126602144c5806d097a19c416285931442335c22985a0810f02145e78a1e810b02140538086810b024c0538919161a029c04240b98a9e0c22049c0930166029c2a040938126029c4b24093814e216c2a082c50b72029c1af80930ce212d400e8957129a154c36e40b38a9e042a053c05d1cfa029c0f8806d00ee0e641d0884d1341029e00080a70f4a29fa053c74b00d9023e16883450bf102260f582bb0b5215cc71040778d0605e4074406d80da023c0598b0d011212ec16289630b5201dc053834509ae19da059c06d00ee16940598b0d097624641628965068a153c184867709ae2532059c06d015e111400e40af8aa60f1203bc06d00ee24cc58684bb1316023c1628a1f02ea2882053c963113626d452e8a8501f6028e1068204813b0e7c00e406d80da021660b803880db000428b8e7d0b5238e4036856b10c901b604e808501f616a42c684cb0c7e19240368059136501b62d48b0b0be6336c25a82c500da26da042c5a9013a2bf44d981a90b1a18740b68b0b15a229641b3833f0109027603b893310e628742d484cb0d82027403380fb0f22284a04ec077126616a40008a1f0b1a18c43d0856b131501de5b18076813738e42b540778ea212ec04d8c170002026c03b809d14da26d40e0889a813b212c0008a5c80ef212c18b8bcf003a02744d08b0714be15340bb88ed066e01da04ec09b179e00743a88499073e223c0f88bec8137212c5e7801d007222644d98049013a29aa044c0011369021e0008962810b0b3c4bd8b33118901362d280e91c42255471e85fd0b122b8a01ec1971349007601e8771010a013401e801d161a266a00ec04d1406022451a80870136221407d80990039026e3a5803c81330d14168845105c619b433a80f50c2e11ba044c087007a013425680890b2616ec5d0899b01f20d1457e866f0d2e0d940d384ae8113396401e4087809a251c042c85b007901f61e58f25195100f601e831505ca00f601e8ac912e225b413e8063807201762d48058807b01344cd8001018600f450185a5128e016603e858c807b0004061884b009a28d44a3803d0392221201ec04d149200f457584e114890136000804d00b215a402e80630b5a030c5bb8adf0bfe08e419f80d2809b013402d854080b30164042854080b3000406180890a9e1bbc0438c8110fa) (ReplayFast.packedGroup 6 0x2cfc04984c7036a051c46340938086212c0814091812209740fe4091808607c45e7809110960ec46b04091979e0312042c0e103fa359203ec09d02ad01c65d48ccf00fa3342037c09d03d1011e5b1819f01c2000458382af03fa1d2419c81b906f20b2c0cf82a516c603845e78751163604dc0d08261111a0dd2021cbcf0002212c3b880390086138c4a5404380861dc401c8ce50ea2126403988b48087212c0508310805f00044a8400b8016034a014c21b043202ec0148118805b083407440198936010200ac0150032308c03d8de8803301bc00e8c26802b3794610807f1bc5002e0ff801d01d50016007802f0b7e164c016800b08f6175c00080150b8a16ec2dc85d31d6e011426b859509b61d4406b8449015e0424334811b0af6010c00c8145000a2a1c4e88093021d010e3a88125018e029a017c5bf0b2600b400a800b0002136c26b87510d6e080451c8018805b16fc2dd859509ae175c2e98751005e00b4054841e805b00040fe804509b6135c0728091001e00b420180af021235c46468d6d17de02d46b7402d8ea2003c2248441005e16fc2dd85b90b2a175c2e98e35005a010c2bf8ab1152e0c9a021c00103fa174c75b857b05fd00be007802f008a135c2df85bb0ea2171400081fd01ca16e40218aff0cd214ec0988085008e0d5407480511a2613046b340518a9e1eca023c75106aa35c46b484eb0bed010e3a88355080602bc6b88d691ada122c150402f8b7e16ec3a8800103fa135c2dc85d31d6e003c380840f05fd006600580d70bae174c14487a10002002c23d84d700323b0c31b81451866046200cc00b074611042eb85d305121e8400a89c9050e0b14005847b0ea21a7c00c802f05be3a1200cc04508262afc23d824d06aa1c8c057810f00e210fa005c47d064a120459780150b8a000415380f9008a175c2e9875100160b1408d87670b7e04742dd802d161204c405b80e90ea200642f884e109fe26ea00cc54f0f6a13ac1e28038802b006400a82c5075612040218b10802b0054240804300a100564c084db09ae005423d8047017e30cc2df85bb0f31014600c8051058a0402085c1f110ed04160628ac480eb033c03a40fd8b4e11442d7844681ef083432b40eb9a4613046ea40e989ca010201fc03f1051039627080b081bb24344fb8e231455036e379889681a3035423640cd8a922f5205fc84b147102be5b8806280eb011407a406387f602fc06683fd0ea201d405784e300c6153c51240af80ea153c0204075819a0ff474085ab0ea2230c00080bf07f629c403a80c3008229cc4ad8893068a083416883c880eb0ba42718a23007201d4102818501f202ba066c3fb0183000403c80730082138c54540bf8f4202fc1fd8399000203042718039137601de0f880768183153c4d640bf87f61e8406689bc8173033c057c04508fd025603c8073138101a61ed806881170f6c251408387b6129a00ec3e1003901fe1f2801c80fb0f9c00e407b87d6007203cc551003901ce2a9801c80df0f7400e406b877e0072032c49f0039014e26a8052808b134c029403f89a2014a012c5c700a5008e2d481828043015c0a7401f8b4e27044858a29068a1572007c07f001e010403280011cfa007c03f8045001a159c00780dd0af63ae401085bf0b8a04d439185930902111400e81cf00fa022c514803f1381008606e8020801f01fc73e800d1d7215ec06e800f004310040a081cf1ab1003e006800f008a030c2e281350e4616fc2c984810ace007c73e8001004223ec05c88ea804300fc0de89ac802337cc2478cfc801f003473e807f01ca3ae42e281290af6003c5bd852d092e122c678400f801e38242468cfe801f2cb41138b48801b01fc73e8073004200340114007800e2614205400d803e03442df85930e46111422083db01ba171409a8481008a01fc0728e7d000201e40fe806b027604a403d800d06aa01bc2a787b3001e085410380c3135a256c0828204801b00040fe85951cd6102c00685170a9e0042006c5910b2603dc04180250019020e72b8975079900462c984f90022395c4ba808306ee0252008c591010613e40128011012b2b84075407b800216fc2c985d7067a020c1bb80eb037a145a03cc5c5026a04ec077406f86aa01bc67e8cd31bd637cc6f38d4108d61c72037c7b30f4e17dc4bb82a103da01e2011c0dd1cfa01fc03980210b8a04d439185bf0b26120402280e5003e000400e806f039e2c6c09d80170432154441e812f012a02bc03d80ef0045025610c801d0aa204bc41e85bf0b26120400080c1027a116c011c01d0aa202fc011817b02ce0d144568cbc8047008c04a839b15e103062df859309020004046801d00f62a5c4ba8677017f019c01180c2815f2adc226402181ca0374200814100de2bcc010407f858a0504583407381ca011400f8e7d0e46000406e8073088a007403781cf0976005c021848500fa01fc03d808b14520d144e0408b803a154c50481ed1ad501fe2df859506aa2a5c4c286fa80fb232445d8159121501ee0a58df31bd60f746f3407380820196022801f1cfa1c8c0008065003a100433882690b2604d4240808d00e6163431884e30072242441f89bc80f3126c6b84065808a007c73e806500e6154c27180391212058c5124073800228a44e083450271011673e872301ba1d442008141003a))) (q (q (ReplayFast.packedGroup 6 0x13e4088802105ed000e07980110962001423485bf0b261ae423e8009005602bc1ff8df319fa30a46a0808b0196063436480691596000a008c0f3006612c4002801100122cda008c4b1000a16fc2c9847d07e202bc008403381e612d400285bf0b2616e423e847f009202bc0194011802237aa019cdeb0012004200ac9d30029007e25a803c803b007400f85b9058a216c3388499096a0234019802300b2150401c84e3129601cc0494023814e019c04e845116be185c011854100e60d3a011c02309f6138c06b4033803e216c16284b5011a0074019803b81d600de27180a680670164680401f803a001c00f896f000e0174069401f800e007400f85a50ace00cc211856c80671694003809b01d1007e2b1801f006500d6039803501d2328408140358b4a12ec06f40338066034c1a28138806701cc1e2803703da22ea00fc5630ba612f433884450082164c019808d006a007c53340358aae132c30b8e610ad602946878038806711fc01a80f9010d0076003801d0063270442d8033137500760038013123e007404a83c4803b010422280548027216c03e885b0b7219c40f8807319021a52003ce7d000d00362ea8148800f00842b480070002153c4e14007804215a400384450d29001e00080210a4e384400380f3001a07f44568d6d029635a2006c0f30a4e384402380210ad2158c75b81bb0686260a003c5271c2200040108007096a00142df88290b2607f4456847f005a013a003c5670a4e001c0008021009a02c41d8800c800f00ec003400d8ace149c708800d0002012c009801d013a01ec0cb8031155901362e485670a4e38440008021020e0cd41d8804b003a00340098b4b00f61c1455684ef013e014a00ec567003a0034009404b9bf614c46cd40479cfa00842938128804303241068021008e0084168804b009a019c053809d09f2038c3c7404d8042012c08884f905a216a42d680a700d614dc37786f50e0e17f4227845905e601142448051096a3822025c02109f20b442d6804b009a20d437083cf00ce3a042c984b1000a11f41cc8af6809b029c22c845100ce12c405c808500120134704848919fd013624a84871a05012e01084f905a216a42d685e105de19ec383844f0096019c22880a68097149c258800500c611f2010c569009600041a2804d05a216a42b785710b5a015c18c806f0a5e083c0368a8f048e398432a861515fa07cc03883630d2e18e4249819b01da048c71b810d004218d4313845508ba057474e80ff060e02044354071809a16b42b8856f00de091c297806d151e0b442d4865501da0af40cd8493021901b62d4806c80df0b442d48e5500db133c33d4057809a096c2b480dc809b0b442b4856700960d14560864b0d320d8c15a800113122432025c0010229011e16883450b5a0bbc099867a807b00ac0028b368013047c004403b83b20022016c135001100ae09880088053002409f82c4804f0024085831503e2219c1688345004e04b445386570ad222a2013c1f110b6228200bc0d50099002e047866716ba0e540c8805700d9002673e85c5097a2c1c00585c5005204ac0a28121097612d400b8001001201c40138053154e07f43a44009960e002c2e280290012049c090812b097612d4000802b01de009c016803c80571d2413b81b0802f0d8418e802b017a0462007c053154d002e58385c5097a1f9c00b800f0002011c01d806f03fa2c2455381b100a61714000804b05920d8474c800a80df1f9c0078749008f1c0410d40178b8a12d400087e7160e09a400b803d008e020c01780b502ea222a023c5c50932011c16880a3098e01bc0a640a3814e028c02040478b8a126401c8ce5013a11cc363863f09c6011c42a403d8b8a12640588095007a01f601c84e3122d00f603e814d0067138c4d6401784d22c1c3f380f9002e009e00485c5004e02c401e8095013a00cc6e98aa30e91009e106804109c6009a00bc7e704360864055813d002e2d320a6c9bb096e29ca07ac00508fd014616080f48087010c028410b8086042a09cc0430271037602180dc803f010c00f414b808617720a4c04302d1051e0218900828b010c1874143808617da0a0c043054104f6021889e8277010c3d9413780861eba097c0431c9d04a60218992824b010c20f411d808621d208dc043144904560218a2a821f010c43c4103808628b2033c04300cd0406021887681e7010c1aa40eb8086288a074c04312710386021893681af010c51340d3808628a2063c0431321031602189108187010c4c740bf8086237205bc04311b502d60178888816300bc43040a98936245a053c0430185024e04e826a8123010c1a08a8c810700bc429406980d2176c0414085858a3aec03a404f9ae22fbc03f8d6c809300147468768806b00d45b883fb00020454020895b0a9e0412023c043018617cc48b4035806a111401c403589c203ca017c035005e138c024402f9cfa011c48a8043008e019c01a802f0b4a216c4a98465009e22cc49384e5007d00be01780478086019c02e8e7d0002216c4d2805b134d00d601a8043008e0124033894b161a01744cf40478086019c0d48047133e16ec3388073078a252a023c5a51511010e18b80010ee22f3c58380470086212c0488b6301c2024c0428079012a01044538a6703822a2a049c0430ee2212c0f580b10326) (ReplayFast.packedGroup 5 0x5a003c0011cfa00440048005000e13a43a58867004e002a003ce7d002200140048527002a04b443382d1000e202a00ace7d000a003c0048007002a003427089ba8023000c0178da5000e16b4000800f00121c9c65b85e31cfa1ec44d68cb70002138c272803f1375003e001800f0012001400080b50032212405f801f00f2004473e88c6803f03ec00080bf11f6138c48380990482231a00cc009001e000400285a903d639f400f8019057607ac1ca401f9cfa00140f58009000216a406180a7000e05ac00dc4fd0229006614a8866801f000400c8005001e001c2d680090b5239f445688c719520aec4bf8097066a0cfc03082e1059e0c9c11c8e1c802f000400b40198002002400780179cfa030a007c00f000e002400282d1041a202c00080db017d003e0018007000a019c007801585a20d1407b400f8012001400780030012000459f400f8006019c00385ad1952000447889a513c20cd416b80888013016c002c00f00120014000835d12dd0016001800f00022544002895a8013005401c844500f2003c0048001002239f448e4011800e08341a28010802b003c0008ce4802332dc32b87290b120e2a007ce7d0006143400e8009002201cc0078015068a32dc2d887290c9a188400b8952802b041448f4011888a19c42d58e7d00721504286801d001e169400484fb002200541a285fe802b000c007891f122a006c48b40118006002400880b301522452008c0030032254a007c5b90ce2000c0398541014209aa006c025001d002600080e1001203a473e80c5000616e4162885b0ce2126401140098006038403380070a9e39f406286210dde1b8c1e7400588a2038c068400396e20fec0088003096a00b407a4003801200540018001003e0014414800c803f12d4024400d896a030407281fd009d001625a8004801300542588005002216fc23e80af0892000c00480bb1052042406685950b92278c0068e490cb21c141eb850e8013000c2588005105216fc2ca85bb119e04942ea800903fa3adc17f401580ea3aec00a84b108060e8c5ed401580ea011400a8011003e12d423e401f80021b5200ac0111c26120a008c5930d25002673e8147025e1b3c19740039cfa007c00884b1000a0f64467800301e6005406780b908fa03e41cc8009027604dc048804306090056008800301e600242728140801312c400285bf0012164c057847c802312d42df85b9009200142c9847d000603cc05780090282052c0328e08801303c46f940038006050c2578003028612b401e400380022dc4001801101e601047088009095a060400a89d3015e30a46f9807f1bd5002602f89ab14e6)) (q (ReplayFast.packedGroup 3 0x36002809d00ed000e00189a68017001c018400980121114053835d000e138c08d400980160024006800909b2001c73e885b006a031a006c85b0006019c04e8007000a043c03981608017000c0048067013a001c002803702360b1424c800b001e04740ee800c801f000c0e480668017000c06b8007023600a40338005016e07d45e28bed022e03e4089811d01b2017a004c00701a6216c01d40079cfa003c005800700120004061820d0a4e005400684450021005619d8563001a039c0568a9100231384075400b8002000c0058005000e019c004810101f63af4336800305a2019c29380a3003603f2005c0070012) (ReplayFast.packedGroup 2 0x60d7400680011cfa001400480070082138c005400d888a000a005c05d1379000e00080031cfa001400582d1001200740074003800600240068e7d0025003602e8004800700140048007001a39f402e8002801b39f40028009003a003400582d1001f22f45ae821f1015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26122 : (runProg 6 (evenMask 217) (s26122,get4 s26122 0) p26122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4567,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5592,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z6816 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3351,(R Z7813 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z261,Z4994,Z261,Z261⟩,⟨Z1124,Z5818,Z1124,Z1124⟩,⟨(R Z2186 u122 122),Z6942,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3579⟩,⟨⟨(R u76 Z467 76),Z5285,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1384,(R Z6268 u77 77),Z1384,Z1384⟩,⟨(R u57 Z2525 57),Z7277,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3823⟩,⟨⟨(R Z701 u77 77),Z5426,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u1 Z1677 1),(R Z6648 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2935 57),(R Z7586 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4631,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z5627,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z6848,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,Z3413⟩,⟨⟨(R u7 Z310 7),Z5036,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z7037 u77 77),Z2253,Z2253⟩,Z3620⟩,⟨⟨(R u76 Z576 76),(R (R Z5323 u90 90) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6352,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7354 u28 28) u77 77),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3879⟩,⟨⟨(R u71 Z739 71),Z5465,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u38 Z1729 38),(R Z6732 u77 77),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2963 121),(R Z7616 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,Z5680,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6880,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3458⟩,⟨⟨(R u71 Z333 71),Z5209,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),Z6080,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u47 Z2310 47),(R Z7097 u28 28),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3710⟩,⟨⟨(R u76 Z592 76),(R Z5355 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,Z6428,Z1554,Z1554⟩,⟨(R Z2660 u116 116),(R Z7459 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4091⟩,⟨⟨(R u76 Z803 76),Z5494,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1782,(R Z6762 u116 116),Z1782,Z1782⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7716 u116 116),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3530⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5249 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6192,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z7173 u77 77),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3775⟩,⟨⟨Z653,(R Z5390 u90 90),Z653,Z653⟩,⟨Z1614,(R Z6528 u116 116),Z1614,Z1614⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7523 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4224⟩,⟨⟨Z859,Z5545,Z859,Z859⟩,⟨Z1822,(R Z6791 u116 116),Z1822,Z1822⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R Z7768 u28 28) u116 116),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4592 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z921 20),Z5609,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u38 Z1879 38),Z6822,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3359,(R Z7828 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z290,Z5015,Z290,Z290⟩,⟨Z1128,(R Z5828 u117 117),Z1128,Z1128⟩,⟨Z2193,Z6948,Z2193,Z2193⟩,Z3594⟩,⟨⟨(R Z491 u90 90),Z5293,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R Z6292 u77 77),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7294 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨Z705,(R Z5434 u107 107),Z705,Z705⟩,⟨(R u65 Z1694 65),Z6700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4636 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),Z5638,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6854 u116 116),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3425⟩,⟨⟨(R u71 Z320 71),(R Z5043 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z6004,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7056 u77 77),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3647⟩,⟨⟨(R u76 Z580 76),(R (R Z5331 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1496 u77 77),Z6368,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2619,(R (R Z7368 u77 77) u116 116),Z2619,Z2619⟩,Z3883⟩,⟨⟨Z774,(R Z5473 u107 107),Z774,Z774⟩,⟨Z1752,(R Z6738 u28 28),Z1752,Z1752⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4931,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1050,Z5688,Z1050,Z1050⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6886,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3472⟩,⟨⟨(R u7 Z337 7),Z5217,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),Z6112,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2342 u111 111),Z7121,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3725⟩,⟨⟨(R u76 Z596 76),(R (R Z5359 u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 Z1572 63),(R Z6456 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2664 u116 116),(R Z7484 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4100⟩,⟨⟨(R u1 Z817 1),Z5511,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z6768 u77 77),Z1790,Z1790⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4403⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4966,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5775 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2136,(R Z6920 u77 77),Z2136,Z2136⟩,Z3545⟩,⟨⟨(R u1 Z392 1),(R Z5254 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z6208,Z1341,Z1341⟩,⟨Z2454,(R Z7213 u116 116),Z2454,Z2454⟩,Z3782⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5397 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,(R Z6548 u28 28),Z1637,Z1637⟩,⟨(R u63 Z2836 63),(R Z7537 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4233⟩,⟨⟨Z873,(R (R Z5555 u107 107) u117 117),Z873,Z873⟩,⟨Z1832,Z6797,Z1832,Z1832⟩,⟨Z3320,Z7778,Z3320,Z3320⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4602 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5613 u117 117),Z943,Z943⟩,⟨(R Z1919 u102 102),Z6832,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3376,(R Z7842 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z297 u102 102),(R Z5022 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),Z5918,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u47 Z2200 47),(R Z6961 u28 28),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3610⟩,⟨⟨(R Z518 u12 12),(R Z5314 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),Z6308,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2581 u54 54),(R Z7303 u77 77),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3866⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5438,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1701 65),(R Z6715 u77 77),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),Z7598,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4655,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),Z5665,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6859,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3441⟩,⟨⟨(R u71 Z325 71),(R Z5196 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z6040 u77 77),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u124 Z2282 124),Z7068,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3665⟩,⟨⟨(R u76 Z584 76),(R (R Z5343 u90 90) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1530 126),(R Z6396 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2632,(R Z7409 u116 116),Z2632,Z2632⟩,(R Z4059 u90 90)⟩,⟨⟨(R u76 Z785 76),(R (R Z5477 u107 107) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1759 u102 102),(R Z6746 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7665 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4940 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z5753 u107 107),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3509⟩,⟨⟨(R u71 Z361 71),Z5228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z6136,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3737⟩,⟨⟨Z606,(R Z5376 u90 90),Z606,Z606⟩,⟨Z1591,Z6472,Z1591,Z1591⟩,⟨(R u20 Z2676 20),Z7495,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5515,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R Z6773 u77 77),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z3199 126),(R Z7742 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4422⟩⟩,⟨⟨⟨Z194,(R Z4982 u107 107),Z194,Z194⟩,⟨Z1105,(R (R Z5792 u107 107) u117 117),Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R Z6926 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3566⟩,⟨⟨(R u1 Z405 1),Z5271,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),(R Z6236 u77 77),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2495 104),Z7223,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3787⟩,⟨⟨Z690,(R (R Z5404 u90 90) u117 117),Z690,Z690⟩,⟨Z1649,Z6576,Z1649,Z1649⟩,⟨(R u63 Z2843 63),(R Z7562 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u20 Z879 20),Z5566,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1845 104),Z6805,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3324,(R Z7785 u116 116),Z3324,Z3324⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4623,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5620 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1923 u117 117),(R Z6841 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3386⟩,⟨⟨(R u7 Z305 7),Z5029,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5968 u77 77),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R Z7007 u116 116),Z2242,Z2242⟩,Z3616⟩,⟨⟨(R Z545 u107 107),(R Z5319 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,Z6324,Z1447,Z1447⟩,⟨(R Z2586 u54 54),(R Z7323 u77 77),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),Z5448,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u121 Z2959 121),Z7604,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4679 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5673 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z6867 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3452⟩,⟨⟨(R u71 Z329 71),(R Z5202 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1187 20),Z6056,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u76 Z2286 76),Z7075,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3674⟩,⟨⟨(R u76 Z588 76),(R Z5347 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),(R Z6409 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2639,(R Z7421 u116 116),Z2639,Z2639⟩,Z4071⟩,⟨⟨(R u76 Z796 76),(R Z5484 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1763 u102 102),Z6756,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R (R Z7695 u28 28) u116 116),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,Z4372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5757 u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519⟩,⟨⟨(R u71 Z365 71),Z5239,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),Z6176,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),(R Z7150 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨Z621,(R (R Z5383 u90 90) u107 107),Z621,Z621⟩,⟨(R Z1603 u127 127),Z6500,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7512 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4203⟩,⟨⟨(R u65 Z851 65),Z5524,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R Z7752 u28 28) u116 116),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4986,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5802 u107 107),Z1116,Z1116⟩,⟨Z2177,Z6933,Z2177,Z2177⟩,Z3572⟩,⟨⟨Z440,(R Z5278 u107 107),Z440,Z440⟩,⟨Z1373,(R Z6252 u77 77),Z1373,Z1373⟩,⟨(R u57 Z2509 57),Z7258,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨Z695,(R Z5422 u107 107),Z695,Z695⟩,⟨(R Z1658 u128 128),(R Z6596 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7572,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4260 u90 90)⟩,⟨⟨Z909,(R Z5577 u117 117),Z909,Z909⟩,⟨(R u104 Z1851 104),Z6809,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3333,Z7799,Z3333,Z3333⟩,Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4571,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z5593,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1868 u116 116),Z6817,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3352,(R Z7817 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u38 Z265 38),Z4996,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1125,(R Z5819 u117 117),Z1125,Z1125⟩,⟨(R Z2187 u122 122),(R Z6944 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3589⟩,⟨⟨(R u76 Z470 76),Z5287,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1387,(R Z6272 u77 77),Z1387,Z1387⟩,⟨(R u121 Z2535 121),(R Z7288 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R Z702 u77 77),(R Z5427 u117 117),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u1 Z1678 1),Z6652,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2936 57),(R Z7588 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z5632,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6849,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3415⟩,⟨⟨(R u7 Z317 7),Z5037,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2263 u60 60),(R Z7051 u116 116),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3642⟩,⟨⟨(R u76 Z577 76),(R Z5327 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6356,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R (R Z7355 u28 28) u77 77),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3880⟩,⟨⟨(R u71 Z748 71),Z5466,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z6733,Z1740,Z1740⟩,⟨(R (R u121 Z2964 121) u122 122),Z7617,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4928 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5681,Z1046,Z1046⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6883 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3469⟩,⟨⟨Z334,Z5212,Z334,Z334⟩,⟨(R u120 Z1212 120),(R Z6096 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2313,Z7100,Z2313,Z2313⟩,Z3712⟩,⟨⟨(R u76 Z593 76),(R Z5356 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 Z1557 63),(R Z6444 u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),Z7461,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4092⟩,⟨⟨Z808,(R Z5495 u117 117),Z808,Z808⟩,⟨Z1787,Z6763,Z1787,Z1787⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7728 u116 116),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4957 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5769,Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z6901 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3531⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5250,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6196 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z7175 u77 77),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3776⟩,⟨⟨Z654,(R Z5391 u90 90),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6532,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7524 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4227⟩,⟨⟨Z864,(R Z5551 u107 107),Z864,Z864⟩,⟨Z1826,Z6793,Z1826,Z1826⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7769,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4594 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z924 20),Z5610,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1888,(R Z6827 u116 116),Z1888,Z1888⟩,⟨Z3372,Z7829,Z3372,Z3372⟩⟩,⟨⟨Z294,Z5016,Z294,Z294⟩,⟨Z1129,Z5838,Z1129,Z1129⟩,⟨(R u47 Z2194 47),Z6953,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3595⟩,⟨⟨Z493,Z5298,Z493,Z493⟩,⟨Z1391,Z6296,Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z7295 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3840⟩,⟨⟨(R u7 Z707 7),Z5435,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z6712 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z7593 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R Z5639 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427⟩,⟨⟨(R u71 Z321 71),(R Z5047 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z6008,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2279,(R Z7059 u77 77),Z2279,Z2279⟩,Z3649⟩,⟨⟨(R u76 Z581 76),(R Z5333 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1497 u77 77),Z6372,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2620,(R (R Z7393 u77 77) u116 116),Z2620,Z2620⟩,Z3884⟩,⟨⟨(R Z779 u12 12),(R Z5474 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,Z6740,Z1753,Z1753⟩,⟨Z3018,(R Z7632 u116 116),Z3018,Z3018⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,(R Z5689 u117 117),Z1051,Z1051⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6887,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3501⟩,⟨⟨(R u7 Z339 7),Z5222,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),Z6116,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2344 u77 77) u111 111),Z7124,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3729⟩,⟨⟨(R u76 Z597 76),(R (R Z5373 u90 90) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1574,Z6460,Z1574,Z1574⟩,⟨Z2665,(R Z7488 u116 116),Z2665,Z2665⟩,Z4103⟩,⟨⟨(R u1 Z823 1),(R Z5512 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z6769 u28 28) u77 77),Z1791,Z1791⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7739 u28 28) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4404⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4971,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5789 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,(R (R Z6922 u28 28) u77 77),Z2151,Z2151⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R Z5268 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,Z6212,Z1355,Z1355⟩,⟨(R u47 Z2461 47),(R Z7217 u28 28),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3783⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5398 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,(R (R Z6564 u28 28) u116 116),Z1638,Z1638⟩,⟨Z2837,(R Z7544 u116 116),Z2837,Z2837⟩,Z4235⟩,⟨⟨(R u20 Z875 20),Z5559,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1833,Z6799,Z1833,Z1833⟩,⟨Z3321,(R Z7780 u116 116),Z3321,Z3321⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4603 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5617 u107 107),Z958,Z958⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6837 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3382,(R Z7851 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z298 u102 102),(R Z5023 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),Z5950,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u47 Z2202 47),(R Z6969 u116 116),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3613⟩,⟨⟨Z519,(R Z5315 u90 90),Z519,Z519⟩,⟨(R u124 Z1427 124),(R Z6309 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2582 u54 54),(R Z7311 u77 77),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5439 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),Z7599,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4659 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5666,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6861 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3443⟩,⟨⟨(R u71 Z326 71),(R Z5198 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z6044,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2283 76),Z7069,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3666⟩,⟨⟨(R u76 Z585 76),(R Z5344 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1535 126),Z6400,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2634,Z7412,Z2634,Z2634⟩,Z4063⟩,⟨⟨Z787,Z5481,Z787,Z787⟩,⟨(R Z1760 u102 102),(R Z6748 u77 77),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3032 57),(R Z7671 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5754 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6891 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3512⟩,⟨⟨(R u71 Z362 71),Z5229,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z6148,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R Z7143 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3738⟩,⟨⟨Z609,(R Z5377 u90 90),Z609,Z609⟩,⟨Z1600,(R Z6488 u116 116),Z1600,Z1600⟩,⟨(R u20 Z2682 20),(R Z7499 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5516,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z6775 u77 77),Z1814,Z1814⟩,⟨(R u126 Z3207 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4429⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4983,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5796 u107 107),Z1108,Z1108⟩,⟨(R Z2162 u46 46),(R Z6928 u77 77),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3568⟩,⟨⟨(R u65 Z415 65),Z5272,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z6240 u77 77),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 Z2498 104),(R Z7225 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3789⟩,⟨⟨Z691,(R (R Z5408 u90 90) u117 117),Z691,Z691⟩,⟨(R Z1654 u128 128),Z6577,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2857 120),(R Z7566 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4255 u90 90)⟩,⟨⟨Z881,Z5567,Z881,Z881⟩,⟨Z1846,Z6806,Z1846,Z1846⟩,⟨Z3325,(R Z7792 u116 116),Z3325,Z3325⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4624,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R (R Z5621 u107 107) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1931 38),(R Z6842 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3388⟩,⟨⟨(R u7 Z306 7),Z5030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5972,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,(R Z7020 u116 116),Z2243,Z2243⟩,Z3617⟩,⟨⟨(R u76 Z573 76),(R Z5320 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,Z6328,Z1461,Z1461⟩,⟨Z2596,(R Z7325 u77 77),Z2596,Z2596⟩,Z3876⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5449,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u38 Z1723 38),Z6724,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2960 121),(R Z7610 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4695 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R Z5674 u107 107),Z1024,Z1024⟩,⟨(R u71 Z2019 71),Z6868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454⟩,⟨⟨(R u71 Z330 71),(R Z5203 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),Z6060,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z7078,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3675⟩,⟨⟨(R u76 Z589 76),(R (R Z5348 u90 90) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1546 126),(R Z6412 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2652,Z7435,Z2652,Z2652⟩,Z4076⟩,⟨⟨(R u76 Z797 76),Z5488,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1764 u102 102),Z6757,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7701,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4948 u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5761,Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z6895,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3522⟩,⟨⟨(R u71 Z366 71),Z5240,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z6180,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z7154,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3757⟩,⟨⟨Z623,(R (R Z5384 u90 90) u107 107),Z623,Z623⟩,⟨(R Z1604 u127 127),Z6508,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7516,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4215⟩,⟨⟨(R u65 Z853 65),Z5525,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6782,Z1818,Z1818⟩,⟨(R u63 (R u47 Z3228 47) 63),(R Z7753 u28 28),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5803 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2180,Z6934,Z2180,Z2180⟩,Z3574⟩,⟨⟨Z459,(R Z5279 u107 107),Z459,Z459⟩,⟨Z1375,(R (R Z6256 u28 28) u77 77),Z1375,Z1375⟩,⟨(R u57 Z2512 57),Z7261,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨Z696,Z5423,Z696,Z696⟩,⟨Z1659,Z6600,Z1659,Z1659⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7578 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5588,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,Z6811,Z1853,Z1853⟩,⟨Z3337,(R Z7801 u116 116),Z3337,Z3337⟩,(R Z4554 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4590 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5594 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z6818,Z1871,Z1871⟩,⟨Z3353,(R Z7821 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u38 Z267 38),Z4997,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1126,Z5823,Z1126,Z1126⟩,⟨(R Z2188 u122 122),Z6946,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3591⟩,⟨⟨(R u76 Z479 76),(R Z5288 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,(R Z6280 u77 77),Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z7289,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨(R Z703 u77 77),Z5431,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u65 Z1689 65),(R Z6668 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4633 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),Z5633,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,Z3422⟩,⟨⟨(R u71 Z318 71),(R Z5038 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5992 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2264 u12 12),(R Z7054 u77 77),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3644⟩,⟨⟨(R u76 Z578 76),(R Z5328 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6360,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7356 u28 28) u77 77),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3881⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z5467,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1741,Z6735,Z1741,Z1741⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7621 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4929,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,Z5682,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6884,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3470⟩,⟨⟨(R u7 Z335 7),Z5214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z6100,Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z7103,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u76 Z594 76),(R Z5357 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1560 63),Z6448,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2662 u116 116),(R Z7466 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4095⟩,⟨⟨Z811,(R Z5499 u117 117),Z811,Z811⟩,⟨Z1788,(R Z6764 u77 77),Z1788,Z1788⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R Z7732 u116 116),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩,Z4399⟩⟩,⟨⟨⟨Z141,Z4958,Z141,Z141⟩,⟨(R Z1097 u30 30),(R Z5770 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6918 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3533⟩,⟨⟨Z387,Z5252,Z387,Z387⟩,⟨(R Z1312 u28 28),Z6200,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z7179 u77 77),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3778⟩,⟨⟨Z657,(R Z5392 u90 90),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),(R (R Z7529 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4231⟩,⟨⟨(R u20 Z866 20),(R Z5552 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1827,Z6795,Z1827,Z1827⟩,⟨Z3318,Z7772,Z3318,Z3318⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4595 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z926 20),Z5611,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,(R Z6829 u28 28),Z1897,Z1897⟩,⟨Z3373,(R Z7832 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z295 u102 102),(R Z5017 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5839 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u47 Z2196 47),(R Z6957 u116 116),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3596⟩,⟨⟨(R Z514 u12 12),(R Z5299 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,Z6300,Z1392,Z1392⟩,⟨Z2560,(R Z7298 u77 77),Z2560,Z2560⟩,Z3854⟩,⟨⟨(R u7 Z710 7),Z5436,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7595 u28 28) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),(R Z5643 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6856,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3428⟩,⟨⟨(R u71 Z322 71),(R Z5193 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z6028,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u124 Z2280 124),(R Z7061 u77 77),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3651⟩,⟨⟨(R u76 Z582 76),(R Z5340 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1498 u77 77),Z6376,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2623,Z7398,Z2623,Z2623⟩,Z3886⟩,⟨⟨(R Z780 u12 12),(R Z5475 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,Z6741,Z1754,Z1754⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7643 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4933 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z5693,Z1054,Z1054⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6888,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3503⟩,⟨⟨(R u7 Z340 7),Z5223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z6120,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z7126 u116 116),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3732⟩,⟨⟨(R u76 Z598 76),(R Z5374 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1580,Z6464,Z1580,Z1580⟩,⟨Z2669,Z7490,Z2669,Z2669⟩,Z4104⟩,⟨⟨(R u1 Z828 1),Z5513,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,(R Z6770 u77 77),Z1794,Z1794⟩,⟨(R u126 Z3197 126),(R Z7740 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4972,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5790 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2157 u46 46),(R Z6923 u77 77),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3563⟩,⟨⟨(R u1 Z402 1),Z5269,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R Z6228 u116 116),Z1358,Z1358⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7218,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3784⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5399 u90 90) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,(R Z6568 u28 28),Z1640,Z1640⟩,⟨(R u63 Z2840 63),(R Z7550 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4236⟩,⟨⟨(R u20 Z877 20),Z5561,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,Z6800,Z1834,Z1834⟩,⟨Z3322,Z7781,Z3322,Z3322⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4604 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5618 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6838,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3384⟩,⟨⟨(R u7 Z302 7),(R Z5024 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5956,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z6990 u116 116),Z2204,Z2204⟩,Z3614⟩,⟨⟨(R u76 Z520 76),(R Z5317 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z6312 u28 28),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2584,(R Z7320 u77 77),Z2584,Z2584⟩,Z3873⟩,⟨⟨(R u7 Z719 7),(R Z5445 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),Z7601,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z5667,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6863,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3445⟩,⟨⟨(R u71 Z327 71),(R Z5200 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z6048,Z1182,Z1182⟩,⟨(R u124 (R u76 Z2284 76) 124),Z7070,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,Z3668⟩,⟨⟨(R u76 Z586 76),(R Z5345 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),Z6404,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2635,(R Z7413 u28 28),Z2635,Z2635⟩,Z4064⟩,⟨⟨Z788,Z5482,Z788,Z788⟩,⟨(R Z1761 u102 102),Z6752,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3033 57),(R Z7690 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4943 u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5755 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2091 57),Z6892,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3515⟩,⟨⟨(R u71 Z363 71),Z5237,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z6168,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),Z7145,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3739⟩,⟨⟨Z618,(R (R Z5378 u90 90) u117 117),Z618,Z618⟩,⟨(R Z1601 u127 127),Z6492,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2735,Z7500,Z2735,Z2735⟩,Z4195⟩,⟨⟨(R u65 Z845 65),(R Z5517 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R (R Z6777 u77 77) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z3208 126),(R Z7748 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4984,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R Z5797 u107 107),Z1113,Z1113⟩,⟨Z2164,(R Z6931 u77 77),Z2164,Z2164⟩,Z3569⟩,⟨⟨(R u65 Z428 65),(R Z5273 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z6244 u77 77),Z1369,Z1369⟩,⟨(R (R Z2503 u111 111) u128 128),Z7241,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3792⟩,⟨⟨Z692,Z5419,Z692,Z692⟩,⟨(R Z1655 u128 128),Z6580,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2858 120),(R Z7568 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4256 u90 90)⟩,⟨⟨Z882,(R Z5568 u117 117),Z882,Z882⟩,⟨Z1848,Z6807,Z1848,Z1848⟩,⟨Z3326,Z7793,Z3326,Z3326⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4627,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5625,Z969,Z969⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z6844 u28 28),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,Z3390⟩,⟨⟨(R u7 Z308 7),Z5031,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,(R Z7032 u116 116),Z2244,Z2244⟩,Z3618⟩,⟨⟨(R u76 Z574 76),(R Z5321 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1464,(R Z6344 u116 116),Z1464,Z1464⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7326 u77 77),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3877⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5450 u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u38 Z1724 38),Z6727,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4696 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5675 u107 107),Z1025,Z1025⟩,⟨(R u71 Z2022 71),(R Z6872 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3455⟩,⟨⟨(R u71 Z331 71),(R (R Z5204 u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R Z6064 u28 28),Z1196,Z1196⟩,⟨(R u124 (R u76 Z2288 76) 124),(R Z7093 u116 116),(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,Z3677⟩,⟨⟨(R u76 Z590 76),(R Z5353 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1547 u90 90),Z6416,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2657,(R Z7442 u116 116),Z2657,Z2657⟩,(R Z4086 u107 107)⟩,⟨⟨Z800,Z5489,Z800,Z800⟩,⟨Z1765,Z6758,Z1765,Z1765⟩,⟨(R u121 Z3059 121),(R Z7703 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5762,Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z6897,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3524⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5241,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1279 121),Z6184,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2396 u102 102),(R Z7156 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3762⟩,⟨⟨Z625,(R (R Z5385 u90 90) u107 107),Z625,Z625⟩,⟨(R Z1605 u127 127),Z6512,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7520 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5526,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6785,Z1820,Z1820⟩,⟨(R u63 Z3229 63),(R (R Z7757 u28 28) u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5807 u107 107) u117 117),Z1121,Z1121⟩,⟨(R Z2183 u122 122),Z6937,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3575⟩,⟨⟨(R Z461 u12 12),(R Z5280 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1376,(R Z6260 u77 77),Z1376,Z1376⟩,⟨(R u57 Z2518 57),(R Z7263 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3806⟩,⟨⟨(R Z699 u77 77),Z5424,(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R u1 Z1663 1),Z6628,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7579,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4266 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5589 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1855 104),Z6812,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3339,Z7802,Z3339,Z3339⟩,(R Z4555 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4591 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5608 u107 107),Z917,Z917⟩,⟨(R u38 Z1874 38),Z6820,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3355,Z7822,Z3355,Z3355⟩⟩,⟨⟨Z268,(R Z5012 u107 107),Z268,Z268⟩,⟨Z1127,(R Z5824 u117 117),Z1127,Z1127⟩,⟨Z2191,Z6947,Z2191,Z2191⟩,Z3593⟩,⟨⟨(R u76 Z481 76),Z5292,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,(R (R Z6288 u77 77) u116 116),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z7293 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨Z704,Z5433,Z704,Z704⟩,⟨(R u65 Z1692 65),Z6672,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4635 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),(R Z5634 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1990 7),Z6852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424⟩,⟨⟨(R u71 Z319 71),Z5042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5996,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7055 u77 77),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3645⟩,⟨⟨(R u76 Z579 76),(R Z5330 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1495,(R Z6364 u28 28),Z1495,Z1495⟩,⟨Z2613,(R Z7364 u77 77),Z2613,Z2613⟩,Z3882⟩,⟨⟨Z758,Z5468,Z758,Z758⟩,⟨Z1746,Z6737,Z1746,Z1746⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7622,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4930,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5687,Z1049,Z1049⟩,⟨(R u104 Z2074 104),(R Z6885 u77 77),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3471⟩,⟨⟨(R u7 Z336 7),Z5216,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),(R Z6108 u77 77),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2326,(R Z7105 u116 116),Z2326,Z2326⟩,Z3715⟩,⟨⟨(R u76 Z595 76),(R Z5358 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 Z1566 63),Z6452,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2663 u116 116),(R Z7472 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4099⟩,⟨⟨(R u1 Z814 1),Z5509,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z6767 u77 77),Z1789,Z1789⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7733 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4400⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4960,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5774,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6919 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534⟩,⟨⟨(R u1 Z389 1),Z5253,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6204,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2423 47),(R Z7200 u116 116),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3780⟩,⟨⟨Z663,(R (R Z5393 u90 90) u117 117),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6544 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z7533,Z2825,Z2825⟩,Z4232⟩,⟨⟨Z869,(R Z5554 u107 107),Z869,Z869⟩,⟨Z1828,(R Z6796 u28 28),Z1828,Z1828⟩,⟨Z3319,(R Z7774 u116 116),Z3319,Z3319⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4596 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5612,Z932,Z932⟩,⟨Z1908,Z6830,Z1908,Z1908⟩,⟨Z3375,(R Z7838 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z296 u102 102),(R Z5021 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),Z5910,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6960,Z2198,Z2198⟩,Z3609⟩,⟨⟨(R Z515 u12 12),(R Z5313 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,Z6304,Z1393,Z1393⟩,⟨Z2576,(R Z7300 u77 77),Z2576,Z2576⟩,Z3861⟩,⟨⟨(R u7 Z713 7),Z5437,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2954 121),(R Z7596 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R Z5663 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3430⟩,⟨⟨(R u71 Z324 71),(R Z5194 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z6032,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2281 76),(R Z7064 u77 77),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3663⟩,⟨⟨(R u76 Z583 76),(R Z5342 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1499 u77 77),Z6380,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2626,Z7405,Z2626,Z2626⟩,Z4055⟩,⟨⟨(R Z783 u12 12),(R Z5476 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,Z6744,Z1758,Z1758⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7656,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4938 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1060,(R Z5694 u117 117),Z1060,Z1060⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z3505⟩,⟨⟨(R u7 Z342 7),Z5227,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z6128,Z1235,Z1235⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z7130 u28 28),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3733⟩,⟨⟨Z605,(R Z5375 u90 90),Z605,Z605⟩,⟨Z1581,Z6468,Z1581,Z1581⟩,⟨(R u20 Z2670 20),(R Z7491 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z830 1),Z5514,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1797,(R Z6772 u77 77),Z1797,Z1797⟩,⟨(R u126 Z3198 126),(R Z7741 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4975 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R Z5791 u107 107),Z1103,Z1103⟩,⟨(R Z2159 u46 46),(R Z6925 u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3564⟩,⟨⟨(R u1 Z404 1),Z5270,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),Z6232,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2491 104),Z7220,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3786⟩,⟨⟨Z689,(R Z5403 u90 90),Z689,Z689⟩,⟨Z1644,Z6572,Z1644,Z1644⟩,⟨(R u63 Z2842 63),(R Z7555 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u20 Z878 20),(R Z5562 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1838,(R Z6804 u116 116),Z1838,Z1838⟩,⟨Z3323,Z7783,Z3323,Z3323⟩,(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4607 u107 107) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5619 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6840 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3385⟩,⟨⟨(R u7 Z304 7),(R (R Z5025 u107 107) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5964,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u47 Z2207 47),(R (R Z6999 u28 28) u116 116),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3615⟩,⟨⟨(R u76 Z525 76),(R (R Z5318 u90 90) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z6316,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R Z2585 u54 54),(R (R Z7322 u28 28) u77 77),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3874⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5447,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1706,Z6718,Z1706,Z1706⟩,⟨(R u121 Z2958 121),(R Z7603 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4315⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5672 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6865,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3446⟩,⟨⟨(R u71 Z328 71),(R Z5201 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z6052,Z1184,Z1184⟩,⟨(R u124 Z2285 124),Z7073,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3670⟩,⟨⟨(R u76 Z587 76),(R Z5346 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1541 126),Z6408,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2637,Z7414,Z2637,Z2637⟩,Z4067⟩,⟨⟨(R u76 Z790 76),Z5483,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1762,Z6755,Z1762,Z1762⟩,⟨(R u57 Z3034 57),(R Z7693 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5756 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2093 57),Z6893,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3517⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5238 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1274 121),(R Z6172 u77 77),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2386 126),Z7148,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3752⟩,⟨⟨Z620,(R (R Z5382 u90 90) u107 107),Z620,Z620⟩,⟨(R Z1602 u127 127),(R Z6496 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2738,Z7506,Z2738,Z2738⟩,Z4196⟩,⟨⟨(R u65 Z849 65),(R Z5523 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6779,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z3209 126),(R Z7750 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4985,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5798 u107 107) u117 117),Z1114,Z1114⟩,⟨Z2173,Z6932,Z2173,Z2173⟩,Z3570⟩,⟨⟨(R Z436 u77 77),(R Z5277 u107 107),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1372,(R Z6248 u77 77),Z1372,Z1372⟩,⟨Z2507,(R (R Z7255 u28 28) u116 116),Z2507,Z2507⟩,Z3801⟩,⟨⟨Z693,Z5421,Z693,Z693⟩,⟨(R Z1656 u128 128),Z6588,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7569,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4259 u90 90)⟩,⟨⟨Z897,(R Z5573 u117 117),Z897,Z897⟩,⟨(R u104 Z1849 104),(R Z6808 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3328,(R Z7796 u116 116),Z3328,Z3328⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4630,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),Z5626,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R Z6846 u28 28) u116 116),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,Z3412⟩,⟨⟨(R u7 Z309 7),(R Z5032 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5980,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2247,(R Z7036 u116 116),Z2247,Z2247⟩,Z3619⟩,⟨⟨(R u76 Z575 76),(R Z5322 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6348,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7337 u77 77),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3878⟩,⟨⟨(R u71 Z736 71),(R Z5464 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z6729 u116 116),Z1726,Z1726⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4921 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5676 u107 107) u117 117),Z1032,Z1032⟩,⟨(R u104 Z2061 104),(R Z6879 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3456⟩,⟨⟨(R u71 Z332 71),Z5208,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1199 20),Z6068,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u76 Z591 76),(R (R Z5354 u90 90) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,⟨Z2658,(R (R Z7451 u28 28) u116 116),Z2658,Z2658⟩,(R Z4087 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z5490 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,Z6760,Z1773,Z1773⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z7714,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩,Z4390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5763,Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z6899 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3528⟩,⟨⟨(R u71 Z368 71),Z5248,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z6188,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2402 47),(R Z7168 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3763⟩,⟨⟨Z652,(R (R (R Z5386 u90 90) u107 107) u117 117),Z652,Z652⟩,⟨Z1606,Z6520,Z1606,Z1606⟩,⟨(R (R Z2744 u54 54) u61 61),Z7521,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5544,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6786,Z1821,Z1821⟩,⟨(R u63 (R u47 Z3230 47) 63),(R (R Z7764 u28 28) u116 116),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1123,Z5817,Z1123,Z1123⟩,⟨(R Z2185 u122 122),Z6939,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3577⟩,⟨⟨(R Z462 u12 12),(R (R Z5281 u107 107) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R Z6264 u77 77),Z1378,Z1378⟩,⟨(R u57 Z2524 57),(R Z7276 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3808⟩,⟨⟨(R Z700 u77 77),Z5425,(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u1 Z1672 1),Z6632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7581,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4267 u90 90)⟩,⟨⟨(R Z913 u84 84),Z5591,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1857 104),Z6814,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3341,(R Z7806 u116 116),Z3341,Z3341⟩,Z4559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26122 ok26122)
