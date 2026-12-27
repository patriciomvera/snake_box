import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s20601 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900818887560986676) (lf 155653) (lf 155653)) (node (lf 35738356244535) (lf 8412724221582542372950) (lf 35738356244535) (lf 35738356244535)) (node (lf 7583965233) (lf 8191029990041315360788) (lf 7583965233) (lf 7583965233)) (lf 8264843990133075312664)) (node (node (lf 1433759) (lf 1080963973643862070) (lf 1433759) (lf 1433759)) (node (lf 40136939708425) (lf 1130485979237498892) (lf 40136939708425) (lf 40136939708425)) (node (lf 3514795) (lf 936857579513495588) (lf 3514795) (lf 3514795)) (lf 1080947480969691160)) (node (node (lf 1286173) (lf 125351439925306) (lf 1286173) (lf 1286173)) (node (lf 5839151171) (lf 138000118186026) (lf 5839151171) (lf 5839151171)) (lf 3506487) (lf 1026906483658948636)) (node (node (lf 26941055131661) (lf 8412679177889687191624) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332689952801) (lf 122052099178504) (lf 53332689952801) (lf 53332689952801)) (lf 3383707) (lf 864785694508711980))) (node (node (node (lf 1597587) (lf 8265105214304626065460) (lf 1597587) (lf 1597587)) (node (lf 175926222913568) (lf 1080989262411497562) (lf 175926222913568) (lf 175926222913568)) (node (lf 2056403) (lf 7305793440084505690132) (lf 2056403) (lf 2056403)) (lf 8855247886883911794712)) (node (node (lf 12013723795) (lf 8486529194683838267446) (lf 12013723795) (lf 12013723795)) (node (lf 58829979623499) (lf 1130488178931875862) (lf 58829979623499) (lf 58829979623499)) (lf 3260687) (lf 8486313007608072929308)) (node (node (lf 10671579287) (lf 8486403099391829803072) (lf 10671579287) (lf 10671579287)) (node (lf 12618104422856248573974) (lf 1130525565012131902) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162439) (lf 85769960767516)) (node (node (lf 1466419) (lf 1008916276150272072) (lf 1466419) (lf 1466419)) (node (lf 15504007363) (lf 108856349163528) (lf 15504007363) (lf 15504007363)) (lf 1080947482513244184) (lf 8412679162496524402732))) (node (node (node (lf 1237127) (lf 98964503199796) (lf 1237127) (lf 1237127)) (node (lf 15235342531) (lf 123153356243040) (lf 15235342531) (lf 15235342531)) (node (lf 16577781975) (lf 936831191234150422) (lf 16577781975) (lf 16577781975)) (lf 864774696439644184)) (node (node (lf 6641530511650192507012) (lf 105560230330426) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5436465223) (lf 137999044444186) (lf 5436465223) (lf 5436465223)) (lf 3293467) (lf 900805692213379100)) (node (node (lf 2885984291) (lf 963875880487796800) (lf 2885984291) (lf 2885984291)) (node (lf 6376087635) (lf 675621309442588680) (lf 6376087635) (lf 6376087635)) (lf 3162463) (lf 810742494819418156)) (node (node (lf 169328347742228) (lf 1035945568885194828) (lf 169328347742228) (lf 169328347742228)) (node (lf 65427854647335) (lf 666609713215078412) (lf 65427854647335) (lf 65427854647335)) (lf 123154362794042) (lf 94566456573996))) (node (node (node (lf 6346382602072256233604) (lf 900819986133090358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56630151028807) (lf 131949852033136) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248952545) (lf 891797393312579610) (lf 17248952545) (lf 17248952545)) (lf 83569997873176)) (node (node (lf 13745439023113) (lf 7114162234) (lf 13745439023113) (lf 13745439023113)) (node (lf 1712209) (lf 138000118136868) (lf 1712209) (lf 1712209)) (lf 3195179) (lf 864776897476165660)) (node (node (lf 161631833481250) (lf 1035933474525855808) (lf 161631833481250) (lf 161631833481250)) (node (lf 69825498701915) (lf 882787994900283400) (lf 69825498701915) (lf 69825498701915)) (lf 3457393) (lf 900814488306401324)) (node (node (lf 1581237) (lf 123153758814284) (lf 1581237) (lf 1581237)) (node (lf 16175177901) (lf 7010456379322219577356) (lf 16175177901) (lf 16175177901)) (lf 1080981567373705302) (lf 98962086772788)))) (node (node (node (node (lf 548883) (lf 8855337974269622157364) (lf 548883) (lf 548883)) (node (lf 1432179870104240182) (lf 1035945569153761366) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 140753663525072) (lf 855765297221861396) (lf 140753663525072) (lf 140753663525072)) (lf 8855139800492854706200)) (node (node (lf 14026940557) (lf 8486466144289054965814) (lf 14026940557) (lf 14026940557)) (node (lf 1477224663142137864) (lf 1130496974353940492) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3211529) (lf 999906875724562470) (lf 3211529) (lf 3211529)) (lf 83571340410904)) (node (node (lf 15944730714125) (lf 1080990361923141690) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728709) (lf 1130514568553513002) (lf 1728709) (lf 1728709)) (lf 3440955) (lf 85769960652828)) (node (node (lf 129754989961386) (lf 963880279473832008) (lf 129754989961386) (lf 129754989961386)) (node (lf 17248821471) (lf 108856349065224) (lf 17248821471) (lf 17248821471)) (lf 3539327) (lf 8265042159511796252716))) (node (node (node (lf 872488965) (lf 98963160776756) (lf 872488965) (lf 872488965)) (node (lf 1597507) (lf 1080990361923141722) (lf 1597507) (lf 1597507)) (node (lf 1728691) (lf 8191246162823429537812) (lf 1728691) (lf 1728691)) (lf 8855256894083166552088)) (node (node (lf 1220629) (lf 1035927976967716918) (lf 1220629) (lf 1220629)) (node (lf 13826089154) (lf 1130496975025029142) (lf 13826089154) (lf 13826089154)) (lf 3227925) (lf 7379517370382741323804)) (node (node (lf 14966579351) (lf 900825487046672448) (lf 14966579351) (lf 14966579351)) (node (lf 122609976631495) (lf 1130525565549002822) (lf 122609976631495) (lf 122609976631495)) (lf 3408201) (lf 1008892085552283676)) (node (node (lf 3959873587) (lf 1035937872572366920) (lf 3959873587) (lf 3959873587)) (node (lf 195719848542276) (lf 936853181466918920) (lf 195719848542276) (lf 195719848542276)) (lf 85771235721244) (lf 1035922479141044268))) (node (node (node (lf 145140366778372) (lf 1026920777309962294) (lf 145140366778372) (lf 145140366778372)) (node (lf 55530505150531) (lf 1080989262411546724) (lf 55530505150531) (lf 55530505150531)) (node (lf 25233924214) (lf 765694403246637078) (lf 25233924214) (lf 25233924214)) (lf 864774699795087384)) (node (node (lf 1252030384833749010) (lf 963880277192015930) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (lf 3244321) (lf 1026906483658801180)) (node (node (lf 6644097059) (lf 1008911876090445888) (lf 6644097059) (lf 6644097059)) (node (lf 6107521051) (lf 81367081844744) (lf 6107521051) (lf 6107521051)) (lf 3440993) (lf 8486313016404165951532)) (node (node (lf 1499191) (lf 123151745499212) (lf 1499191) (lf 1499191)) (node (lf 135255434215622) (lf 7231790286609372577804) (lf 135255434215622) (lf 135255434215622)) (lf 105562445267008) (lf 819754093328646196))) (node (node (node (lf 774704907278172292) (lf 8412616117599299239990) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12027736546106405347394) (lf 137999044263944) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 3162371) (lf 108856349081632) (lf 3162371) (lf 3162371)) (lf 963853890255241240)) (node (node (lf 1261021641035644936) (lf 1026938369496236090) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62128917192781) (lf 138001997414436) (lf 62128917192781) (lf 62128917192781)) (lf 3178801) (lf 7896107269240841109532)) (node (node (lf 1400875) (lf 105561572851776) (lf 1400875) (lf 1400875)) (node (lf 69825364418639) (lf 84664543035400) (lf 69825364418639) (lf 69825364418639)) (lf 3252619) (lf 1008900880973905964)) (node (node (lf 34638576050203) (lf 126450951569484) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523751531) (lf 891789696731185164) (lf 8523751531) (lf 8523751531)) (lf 1026943869403299936) (lf 98964100038708)))) (node (node (node (node (lf 1138821) (lf 98962086920244) (lf 1138821) (lf 1138821)) (node (lf 105565935550622) (lf 117656200872022) (lf 105565935550622) (lf 105565935550622)) (node (lf 811059) (lf 999880487445200916) (lf 811059) (lf 811059)) (lf 8486276976612030644248)) (node (node (lf 3422724115) (lf 1008906378532306998) (lf 3422724115) (lf 3422724115)) (node (lf 14027399367) (lf 1130488178797658132) (lf 14027399367) (lf 14027399367)) (node (lf 3178765) (lf 936856480001851440) (lf 3178765) (lf 3178765)) (lf 7895981168451274506268)) (node (node (lf 103914386186389) (lf 8053932090) (lf 103914386186389) (lf 103914386186389)) (node (lf 1761367) (lf 138001997414448) (lf 1761367) (lf 1761367)) (lf 3277119) (lf 8486466129995403804700)) (node (node (lf 129754989961356) (lf 109958277054536) (lf 129754989961356) (lf 129754989961356)) (node (lf 6913040483) (lf 108856349081608) (lf 6913040483) (lf 6913040483)) (lf 83571943882776) (lf 900814491527741484))) (node (node (node (lf 1409392645) (lf 8486511179185817124916) (lf 1409392645) (lf 1409392645)) (node (lf 5570617411) (lf 8053932122) (lf 5570617411) (lf 5570617411)) (node (lf 8121147479) (lf 82465922482198) (lf 8121147479) (lf 8121147479)) (lf 83567984459800)) (node (node (lf 10182836931262867980292) (lf 100064014712886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 113263322349706) (lf 1130512368188047382) (lf 113263322349706) (lf 113263322349706)) (lf 3227927) (lf 8264961085922410414108)) (node (node (lf 53328528777241) (lf 1026926274868248640) (lf 53328528777241) (lf 53328528777241)) (node (lf 1761481) (lf 666609712007053320) (lf 1761481) (lf 1761481)) (lf 3342667) (lf 8486529180390187106332)) (node (node (lf 12148170899) (lf 109959216709704) (lf 12148170899) (lf 12148170899)) (node (lf 195719848296484) (lf 909835981346619400) (lf 195719848296484) (lf 195719848296484)) (lf 963864887317676076) (lf 1008900881645305900))) (node (node (node (lf 1400971) (lf 7379562420672666271798) (lf 1400971) (lf 1400971)) (node (lf 15369543875) (lf 126451891126374) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 7231979443291280621590) (lf 2056429) (lf 2056429)) (lf 8486403077401597247512)) (node (node (lf 118209782145171) (lf 109958276907066) (lf 118209782145171) (lf 118209782145171)) (node (lf 778319) (lf 138000118136864) (lf 778319) (lf 778319)) (lf 3227941) (lf 85769960505372)) (node (node (lf 55528894275619) (lf 105561572720704) (lf 55528894275619) (lf 55528894275619)) (node (lf 745549) (lf 999880487445102600) (lf 745549) (lf 745549)) (lf 3457381) (lf 7379517379178834346028)) (node (node (lf 11437512784544503578662) (lf 131948912263244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892553) (lf 8191020978444014092300) (lf 1892553) (lf 1892553)) (lf 117656804573260) (lf 819754095341912116))) (node (node (node (lf 1433745) (lf 900819989085880374) (lf 1433745) (lf 1433745)) (node (lf 127008023044291) (lf 138000118136840) (lf 127008023044291) (lf 127008023044291)) (node (lf 3227907) (lf 891820483057057824) (lf 3227907) (lf 3227907)) (lf 8412724187497681911832)) (node (node (lf 50031738724379) (lf 126450683035706) (lf 50031738724379) (lf 50031738724379)) (node (lf 132506252353737) (lf 138000118136870) (lf 132506252353737) (lf 132506252353737)) (lf 3309873) (lf 8486403079600620503068)) (node (node (lf 1342130966025822242) (lf 109957203198024) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123160269340878) (lf 2416181256) (lf 123160269340878) (lf 123160269340878)) (lf 3449251) (lf 94566053527596)) (node (node (lf 1414162721943142426) (lf 131948912394316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8523702375) (lf 7305766414088694906892) (lf 8523702375) (lf 8523702375)) (lf 123154363039840) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335431) (lf 98963160662068) (lf 1335431) (lf 1335431)) (node (lf 1581121) (lf 1080987063388209242) (lf 1581121) (lf 1581121)) (node (lf 2023651) (lf 936830091722539028) (lf 2023651) (lf 2023651)) (lf 810731499703140376)) (node (node (lf 5570224147) (lf 8486511180285328752694) (lf 5570224147) (lf 5570224147)) (node (lf 1646789) (lf 137998641790996) (lf 1646789) (lf 1646789)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453)) (lf 774704905868115996)) (node (node (lf 103364630364308) (lf 7896107289032050409536) (lf 103364630364308) (lf 103364630364308)) (node (lf 65426780905495) (lf 1130511271360757822) (lf 65426780905495) (lf 65426780905495)) (lf 3440961) (lf 1026906483659063324)) (node (node (lf 1369155863667154988) (lf 8412724213885960978504) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7181492323) (lf 882798990016725000) (lf 7181492323) (lf 7181492323)) (lf 83571944144920) (lf 1035922479140929580))) (node (node (node (lf 4630814725) (lf 1026919679543509044) (lf 4630814725) (lf 4630814725)) (node (lf 14161584323) (lf 8456699994) (lf 14161584323) (lf 14161584323)) (node (lf 8523800631) (lf 936831191234117654) (lf 8523800631) (lf 8523800631)) (lf 1080947480969297944)) (node (node (lf 12147957909) (lf 900825483422728250) (lf 12147957909) (lf 12147957909)) (node (lf 44535388872717) (lf 137999044313114) (lf 44535388872717) (lf 44535388872717)) (lf 3162395) (lf 8855256896282189807644)) (node (node (lf 1297089471455658008) (lf 105561169952832) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1843401) (lf 765688905285599240) (lf 1843401) (lf 1843401)) (lf 3359063) (lf 1035913683316555804)) (node (node (lf 1482805) (lf 109959619477576) (lf 1482805) (lf 1482805)) (node (lf 6913024039) (lf 999913472794427400) (lf 6913024039) (lf 6913024039)) (lf 94567329153068) (lf 8855464070661142249516))) (node (node (node (lf 1206988891270258692) (lf 864791191127326774) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1630279) (lf 126452293894246) (lf 1630279) (lf 1630279)) (node (lf 1941693) (lf 8191237156723686408214) (lf 1941693) (lf 1941693)) (lf 83568924131352)) (node (node (lf 7896026202252887867526) (lf 6040420410) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13893198023) (lf 138002265882656) (lf 13893198023) (lf 13893198023)) (lf 3227943) (lf 864776896402423836)) (node (node (lf 55528894275589) (lf 8486529200181396406336) (lf 55528894275589) (lf 55528894275589)) (node (lf 630813) (lf 82465922400264) (lf 630813) (lf 630813)) (lf 3457387) (lf 8412535047308448284716)) (node (node (lf 1107989974220161174) (lf 1035951066443415628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 131956832239816) (lf 675616913140924428) (lf 131956832239816) (lf 131956832239816)) (lf 9060728908) (lf 864790088797077556))) (node (node (node (lf 1695883) (lf 1008906378532192310) (lf 1695883) (lf 1695883)) (node (lf 8486466157489772093574) (lf 138001997414408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 3318163) (lf 999907975236206624) (lf 3318163) (lf 3318163)) (lf 1026904285038542872)) (node (node (lf 711654513434574986) (lf 1026943867054456890) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8855446076609906933904) (lf 138001997414438) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3522869) (lf 900805695837372444)) (node (node (lf 94569476931722) (lf 1080973869248512072) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008928926440472734) (lf 107756703186952) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3187075) (lf 8265006130714777223212)) (node (node (lf 12685058221) (lf 131949851967564) (lf 12685058221) (lf 12685058221)) (node (lf 1648379043383132238) (lf 675621310516346900) (lf 1648379043383132238) (lf 1648379043383132238)) (lf 9329164394) (lf 864790092555223092))))) (node (node (node (node (node (lf 286725) (lf 8265042163909842763828) (lf 286725) (lf 286725)) (node (lf 69823350956091) (lf 8486529212276024311894) (lf 69823350956091) (lf 69823350956091)) (node (lf 202317723467824) (lf 7010456383720266088468) (lf 202317723467824) (lf 202317723467824)) (lf 8412417942723020161048)) (node (node (lf 1695903) (lf 100063611813942) (lf 1695903) (lf 1695903)) (node (lf 44535120453641) (lf 1130488178260787212) (lf 44535120453641) (lf 44535120453641)) (node (lf 3547567) (lf 108856349163558) (lf 3547567) (lf 3547567)) (lf 83570937643032)) (node (node (lf 18143888236565) (lf 1080989262411497530) (lf 18143888236565) (lf 18143888236565)) (node (lf 5839151123) (lf 1130507971483648042) (lf 5839151123) (lf 5839151123)) (lf 3522871) (lf 1035913683047907356)) (node (node (lf 24741897609229) (lf 8486466154184659615816) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223393) (lf 93461307228168) (lf 6510223393) (lf 6510223393)) (lf 3408255) (lf 864785694911365164))) (node (node (node (lf 1597603) (lf 8486466143189543338036) (lf 1597603) (lf 1597603)) (node (lf 12953575613) (lf 125352379449434) (lf 12953575613) (lf 12953575613)) (node (lf 2056371) (lf 7674728321559367811092) (lf 2056371) (lf 2056371)) (lf 7379517368183718068248)) (node (node (lf 12013756563) (lf 1026920777712959542) (lf 12013756563) (lf 12013756563)) (node (lf 58829979639883) (lf 137998775877654) (lf 58829979639883) (lf 58829979639883)) (lf 3293455) (lf 8855247889082935050268)) (node (node (lf 12819095707) (lf 900825485704495168) (lf 12819095707) (lf 12819095707)) (node (lf 14967038151) (lf 1130525565414785092) (lf 14967038151) (lf 14967038151)) (lf 3227975) (lf 85770363420700)) (node (node (lf 3691421747) (lf 8855464086054305038408) (lf 3691421747) (lf 3691421747)) (node (lf 15504007331) (lf 114354578391048) (lf 15504007331) (lf 15504007331)) (lf 83571944390680) (lf 8486466138791496826924))) (node (node (node (lf 1630343) (lf 900819985864540214) (lf 1630343) (lf 1630343)) (node (lf 15235375299) (lf 1080987063925211232) (lf 15235375299) (lf 15235375299)) (node (lf 16577781943) (lf 882787994900414486) (lf 16577781943) (lf 16577781943)) (lf 8486367048604578218008)) (node (node (lf 1237015) (lf 105561169854522) (lf 1237015) (lf 1237015)) (node (lf 6376005711) (lf 1130507970409906202) (lf 6376005711) (lf 6376005711)) (lf 3326235) (lf 85767007715356)) (node (node (lf 3422855203) (lf 8855401031261475225664) (lf 3422855203) (lf 3422855203)) (node (lf 6376087627) (lf 693635708220506120) (lf 6376087627) (lf 6376087627)) (lf 3211615) (lf 7084360466799689891884)) (node (node (lf 12148170901) (lf 117654858416204) (lf 12148170901) (lf 12148170901)) (node (lf 13208400238163494748198) (lf 6272559594774731063308) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9329000506) (lf 1080958477025542188))) (node (node (node (lf 702640716170477700) (lf 7896107283534492270646) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 56630687899719) (lf 137998104625160) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248952513) (lf 936833390257373210) (lf 17248952513) (lf 17248952513)) (lf 1080947480969445400)) (node (node (lf 18143619768329) (lf 131948912148538) (lf 18143619768329) (lf 18143619768329)) (node (lf 53331750412361) (lf 16844718116) (lf 53331750412361) (lf 53331750412361)) (lf 3244331) (lf 8855301932278463594524)) (node (node (lf 161635054706722) (lf 8855473088855513284672) (lf 161635054706722) (lf 161635054706722)) (node (lf 69825498701911) (lf 891795194289242120) (lf 69825498701911) (lf 69825498701911)) (lf 3482023) (lf 94563100737580)) (node (node (lf 1482905) (lf 125351439925324) (lf 1482905) (lf 1482905)) (node (lf 15906676909) (lf 7305604284502109274124) (lf 15906676909) (lf 15906676909)) (lf 117656804851798) (lf 1008905279020417076)))) (node (node (node (node (lf 548899) (lf 900818889574252596) (lf 548899) (lf 548899)) (node (lf 1432213954964701238) (lf 8855473100950141190230) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 974947) (lf 882786895388737556) (lf 974947) (lf 974947)) (lf 702645112806801432)) (node (node (lf 1204243) (lf 963870382929657910) (lf 1204243) (lf 1204243)) (node (lf 114912455614661) (lf 1130507969470382092) (lf 114912455614661) (lf 114912455614661)) (node (lf 3227913) (lf 936857579513495590) (lf 3227913) (lf 3227913)) (lf 6715389547731715719196)) (node (node (lf 1946378261) (lf 126451891093562) (lf 1946378261) (lf 1946378261)) (node (lf 1728661) (lf 1130517867088445482) (lf 1728661) (lf 1728661)) (lf 3473723) (lf 85770363306012)) (node (node (lf 129753983303820) (lf 963880279876485192) (lf 129753983303820) (lf 129753983303820)) (node (lf 17248821457) (lf 114354578292744) (lf 17248821457) (lf 17248821457)) (lf 702645113813434392) (lf 8412616112101741101100))) (node (node (node (lf 1409359877) (lf 1080962874132348980) (lf 1409359877) (lf 1409359877)) (node (lf 4765294659) (lf 126451891093594) (lf 4765294659) (lf 4765294659)) (node (lf 1126035161941164210) (lf 8191291198819703324692) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 819738703118647320)) (node (node (lf 29138736029715) (lf 1035927978309894198) (lf 29138736029715) (lf 29138736029715)) (node (lf 113263322349706) (lf 137998776008726) (lf 113263322349706) (lf 113263322349706)) (lf 3277077) (lf 819740899189112860)) (node (node (lf 14966841503) (lf 963875879145537600) (lf 14966841503) (lf 14966841503)) (node (lf 122609976533143) (lf 1130517869235929162) (lf 122609976533143) (lf 122609976533143)) (lf 3457353) (lf 8855446047466539712540)) (node (node (lf 3959840787) (lf 8855473093253559795784) (lf 3959840787) (lf 3959840787)) (node (lf 195719848542244) (lf 891820483057057800) (lf 195719848542244) (lf 195719848542244)) (lf 85771235835932) (lf 94565114265644))) (node (node (node (lf 145140366901257) (lf 100062672142390) (lf 145140366901257) (lf 145140366901257)) (node (lf 55530505183301) (lf 125352782151780) (lf 55530505183301) (lf 55530505183301)) (node (lf 25233924214) (lf 7305676347593705472022) (lf 25233924214) (lf 25233924214)) (lf 7896107267041817853976)) (node (node (lf 1252047977019793426) (lf 109957203165242) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 647243) (lf 1130517866014703642) (lf 647243) (lf 647243)) (lf 3277089) (lf 1035913683047759900)) (node (node (lf 12013887651) (lf 1026926274868363328) (lf 12013887651) (lf 12013887651)) (node (lf 52232909905947) (lf 882786895388639240) (lf 52232909905947) (lf 52232909905947)) (lf 3514795) (lf 810742499382820908)) (node (node (lf 30239992635415) (lf 125351037190220) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175128805) (lf 7305577262904345001996) (lf 16175128805) (lf 16175128805)) (lf 109960223096904) (lf 7896026217641687826484))) (node (node (node (lf 2211918) (lf 8486403093894271664182) (lf 2211918) (lf 2211918)) (node (lf 12027736550504854519879) (lf 16844587016) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 3187075) (lf 114354578309152) (lf 3187075) (lf 3187075)) (lf 1008889885857890328)) (node (node (lf 1253527) (lf 117654858416186) (lf 1253527) (lf 1253527)) (node (lf 62128917192777) (lf 138002265882660) (lf 62128917192777) (lf 62128917192777)) (lf 3211569) (lf 900805693421453340)) (node (node (lf 58827831877675) (lf 1080969472141819968) (lf 58827831877675) (lf 58827831877675)) (node (lf 12913153249393756520526) (lf 882790193923571720) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3375481) (lf 1035922479140782124)) (node (node (lf 1414164371814629418) (lf 1080990361923141708) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7584178255) (lf 936825693675978764) (lf 7584178255) (lf 7584178255)) (lf 1035951068658057312) (lf 7379562419573154644020)))) (node (node (node (node (lf 1204357) (lf 1008905279020564532) (lf 1204357) (lf 1204357)) (node (lf 105565935485086) (lf 1026943867054456922) (lf 105565935485086) (lf 105565935485086)) (node (lf 679987) (lf 891794094777729044) (lf 679987) (lf 679987)) (lf 774702705905336344)) (node (node (lf 5570207763) (lf 1026920777310224438) (lf 5570207763) (lf 5570207763)) (node (lf 14027399367) (lf 137998641659924) (lf 14027399367) (lf 14027399367)) (node (lf 3195149) (lf 936857579513495600) (lf 3195149) (lf 3195149)) (lf 774704903854850076)) (node (node (lf 103914386186381) (lf 8456585274) (lf 103914386186381) (lf 103914386186381)) (node (lf 52232641470487) (lf 138002265882672) (lf 52232641470487) (lf 52232641470487)) (lf 3350935) (lf 963856089278496796)) (node (node (lf 12819226795) (lf 1080973869248626760) (lf 12819226795) (lf 12819226795)) (node (lf 7181475939) (lf 114354578309128) (lf 7181475939) (lf 7181475939)) (lf 900803497418096664) (lf 900814491930394668))) (node (node (node (lf 2483134469) (lf 8855446060660679245876) (lf 2483134469) (lf 2483134469)) (node (lf 6644359235) (lf 8456585306) (lf 6644359235) (lf 6644359235)) (node (lf 8121147447) (lf 82466593570838) (lf 8121147447) (lf 8121147447)) (lf 1008889885857628184)) (node (node (lf 10537312403) (lf 1080963974181027894) (lf 10537312403) (lf 10537312403)) (node (lf 44535388921925) (lf 1130514567211335702) (lf 44535388921925) (lf 44535388921925)) (lf 3277079) (lf 8412535038512355262492)) (node (node (lf 53330676293661) (lf 1035933474257207360) (lf 53330676293661) (lf 53330676293661)) (node (lf 1761433) (lf 675616911396012040) (lf 1761433) (lf 1761433)) (lf 3391821) (lf 1026906484061798428)) (node (node (lf 12282388643) (lf 109959619362888) (lf 12282388643) (lf 12282388643)) (node (lf 129757741859012) (lf 936857579513495560) (lf 129757741859012) (lf 129757741859012)) (lf 1008900883591462956) (lf 8855446056262632734764))) (node (node (node (lf 1663115) (lf 864791189114060854) (lf 1663115) (lf 1663115)) (node (lf 13490495621) (lf 126452293779558) (lf 13490495621) (lf 13490495621)) (node (lf 2056381) (lf 7305766419586253045782) (lf 2056381) (lf 2056381)) (lf 900803495471939608)) (node (node (lf 118209782210711) (lf 1080973869248479290) (lf 118209782210711) (lf 118209782210711)) (node (lf 14027448523) (lf 16844718112) (lf 14027448523) (lf 14027448523)) (lf 3260709) (lf 85770363158556)) (node (node (lf 29140078338053) (lf 8412724209487914467392) (lf 29140078338053) (lf 29140078338053)) (node (lf 745501) (lf 693636807732150280) (lf 745501) (lf 745501)) (lf 3539301) (lf 819749695282135084)) (node (node (lf 11437512784544503578646) (lf 8053801036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1974501) (lf 675616912067182604) (lf 1974501) (lf 1974501)) (lf 9328869452) (lf 8855256909476329340980))) (node (node (node (lf 1695889) (lf 900819989488533558) (lf 1695889) (lf 1695889)) (node (lf 7896134315035445444742) (lf 16844718088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 3252619) (lf 936856480001851424) (lf 3252619) (lf 3252619)) (lf 1008889886529028120)) (node (node (lf 1270046982634954770) (lf 7114276922) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1080987069898670280) (lf 16844718118) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3375413) (lf 900805694495195164)) (node (node (lf 1342130966965346338) (lf 1026930672914759752) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1008928926440472734) (lf 2550398984) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473785) (lf 94566456180780)) (node (node (lf 12953559221) (lf 8053932108) (lf 12953559221) (lf 12953559221)) (node (lf 7181492303) (lf 7674728317161321299980) (lf 7181492303) (lf 7181492303)) (lf 1080990363466727526) (lf 8486367063997741006900)))) (node (node (node (node (lf 1597575) (lf 1080962874132234292) (lf 1597575) (lf 1597575)) (node (lf 35738356162593) (lf 123153356161114) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023635) (lf 7305676346494193844244) (lf 2023635) (lf 2023635)) (lf 7379508360984463310872)) (node (node (lf 10134659219) (lf 1008906379203444790) (lf 10134659219) (lf 10134659219)) (node (lf 1712329) (lf 1130507970007253012) (lf 1712329) (lf 1712329)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)) (lf 810733699934355484)) (node (node (lf 103364630364300) (lf 900825484630753344) (lf 103364630364300) (lf 103364630364300)) (node (lf 12618104422856248672326) (lf 1130512370872401982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473729) (lf 1035913683048022044)) (node (node (lf 167133284016172) (lf 8486511190180933402696) (lf 167133284016172) (lf 167133284016172)) (node (lf 7181459523) (lf 891806189405683720) (lf 7181459523) (lf 7181459523)) (lf 1008889888475185176) (lf 94565114150956))) (node (node (node (lf 10000375941) (lf 8855473082258443518004) (lf 10000375941) (lf 10000375941)) (node (lf 15235326147) (lf 1026943867457142880) (lf 15235326147) (lf 15235326147)) (node (lf 7986798679) (lf 999881586956828694) (lf 7986798679) (lf 7986798679)) (lf 83570937249816)) (node (node (lf 10537312389) (lf 105558217064506) (lf 10537312389) (lf 10537312389)) (node (lf 12248998395249496195084) (lf 137999044345882) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3195163) (lf 819740902141902876)) (node (node (lf 1297089473536073752) (lf 105561572606016) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1843353) (lf 76969035268104) (lf 1843353) (lf 1843353)) (lf 3424599) (lf 1080949679992946716)) (node (node (lf 29140480991253) (lf 117653784674380) (lf 29140480991253) (lf 29140480991253)) (node (lf 56631493189671) (lf 5534689831825006821388) (lf 56631493189671) (lf 56631493189671)) (lf 1008905281637974068) (lf 1026915281496997932))) (node (node (node (lf 1207006483456303108) (lf 8855301946572114755638) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 47833655337027) (lf 131949449314410) (lf 47833655337027) (lf 47833655337027)) (node (lf 140754267504828) (lf 7674737329858134196246) (lf 140754267504828) (lf 140754267504828)) (lf 1008889885857775640)) (node (node (lf 7896026205551489900678) (lf 123151745384506) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14966972619) (lf 138002668584992) (lf 14966972619) (lf 14966972619)) (lf 3260711) (lf 8265006121918684200988)) (node (node (lf 10773132750418740527108) (lf 1026926275271098432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1567305452923486236) (lf 765694402843820040) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3244399) (lf 819749697295401004)) (node (node (lf 1499317) (lf 123152416637004) (lf 1499317) (lf 1499317)) (node (lf 7181262891) (lf 7231799293808627335180) (lf 7181262891) (lf 7181262891)) (lf 117656804606038) (lf 900818886352912436))) (node (node (node (lf 1302663) (lf 1026920777310109750) (lf 1302663) (lf 1302663)) (node (lf 8486466157489704943750) (lf 138002265882632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 3350935) (lf 108856349081636) (lf 3350935) (lf 3350935)) (lf 8855464059666025971736)) (node (node (lf 86871888846986) (lf 123152416636986) (lf 86871888846986) (lf 86871888846986)) (node (lf 1080987069898621072) (lf 138002265882662) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3359031) (lf 963856087936237596)) (node (node (lf 95668988559498) (lf 109959216463944) (lf 95668988559498) (lf 95668988559498)) (node (lf 122609909481630) (lf 108856349032456) (lf 122609909481630) (lf 122609909481630)) (lf 3219847) (lf 8486367059599694495788)) (node (node (lf 12685058205) (lf 8456699980) (lf 12685058205) (lf 12685058205)) (node (lf 1648386740367212622) (lf 7231799298206673846292) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 6346382606463792283672) (lf 864790092957876276))))) (node (node (node (node (node (lf 548869) (lf 8412616116499787612212) (lf 548869) (lf 548869)) (node (lf 69823350956087) (lf 1026938369899003990) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177937) (lf 7305604288900155785236) (lf 16175177937) (lf 16175177937)) (lf 8486204919017992585240)) (node (node (lf 1695919) (lf 100064014467126) (lf 1695919) (lf 1695919)) (node (lf 44535120437257) (lf 137998104821772) (lf 44535120437257) (lf 44535120437257)) (node (lf 3383707) (lf 891820483057057830) (lf 3383707) (lf 3383707)) (lf 1080947481506611224)) (node (node (lf 18143888236557) (lf 125352782102586) (lf 18143888236557) (lf 18143888236557)) (node (lf 1761491) (lf 1130511270018580522) (lf 1761491) (lf 1761491)) (lf 3359035) (lf 85769021128732)) (node (node (lf 26941055082509) (lf 963880278534307912) (lf 26941055082509) (lf 26941055082509)) (node (lf 1585320401457250336) (lf 3221520392) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3441023) (lf 7896107278036934131756))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020679220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 17248559295) (lf 125352782102618) (lf 17248559295) (lf 17248559295)) (node (lf 1859795) (lf 8191237155624174780436) (lf 1859795) (lf 1859795)) (lf 819738700165857304)) (node (node (lf 14161240211) (lf 8855464076158700388406) (lf 14161240211) (lf 14161240211)) (node (lf 12175256455500821782594) (lf 137998775910422) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 3326223) (lf 819740897981153308)) (node (node (lf 14966579355) (lf 8855337980866691924032) (lf 14966579355) (lf 14966579355)) (node (lf 14967038103) (lf 1130514570432561222) (lf 14967038103) (lf 14967038103)) (lf 3293511) (lf 8412724189696705167388)) (node (node (lf 3959857203) (lf 1026930674257133640) (lf 3959857203) (lf 3959857203)) (node (lf 1035953273856082082) (lf 882809985133166600) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 83571944439832) (lf 963864886713696300))) (node (node (node (lf 145137145552900) (lf 100060658876470) (lf 145137145552900) (lf 145137145552900)) (node (lf 1613893) (lf 123153759010912) (lf 1613893) (lf 1613893)) (node (lf 16577650871) (lf 891795194289373206) (lf 16577650871) (lf 16577650871)) (lf 864774698452910104)) (node (node (lf 30238247673875) (lf 105561572507706) (lf 30238247673875) (lf 30238247673875)) (node (lf 663631) (lf 1130511268944838682) (lf 663631) (lf 663631)) (lf 3178785) (lf 85767947239452)) (node (node (lf 2886000675) (lf 963875881427320896) (lf 2886000675) (lf 2886000675)) (node (lf 6376087579) (lf 81366276538376) (lf 6376087579) (lf 6376087579)) (lf 3277151) (lf 810742496027377708)) (node (node (lf 12685058197) (lf 117655797940300) (lf 12685058197) (lf 12685058197)) (node (lf 15504007367) (lf 666609713886167052) (lf 15504007367) (lf 15504007367)) (lf 105562176585792) (lf 94566456688684))) (node (node (node (lf 774698310208405636) (lf 900819987072614454) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 56630687883331) (lf 137998641561608) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248821441) (lf 114354578292768) (lf 17248821441) (lf 17248821441)) (lf 83570937397272)) (node (node (lf 18143619751945) (lf 8053686330) (lf 18143619751945) (lf 18143619751945)) (node (lf 53331750395977) (lf 138001460477988) (lf 53331750395977) (lf 53331750395977)) (lf 3260715) (lf 864776898818342940)) (node (node (lf 161635054829607) (lf 1080969471202246720) (lf 161635054829607) (lf 161635054829607)) (node (lf 69825498701903) (lf 936831191234035720) (lf 69825498701903) (lf 69825498701903)) (lf 3359091) (lf 963864884029112364)) (node (node (lf 1581209) (lf 125352379449420) (lf 1581209) (lf 1581209)) (node (lf 131957302001836) (lf 7674539165976971395084) (lf 131957302001836) (lf 131957302001836)) (lf 126452897726554) (lf 1035926877187293236)))) (node (node (node (node (lf 1161964990027153412) (lf 900818889976905780) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 864796144030826654) (lf 1035945570495938646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 974899) (lf 891794094777696276) (lf 974899) (lf 974899)) (lf 6641602569237720039448)) (node (node (lf 1543675923) (lf 8855401025763917086774) (lf 1543675923) (lf 1543675923)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 3260681) (lf 7674728333653995716650) (lf 3260681) (lf 3260681)) (lf 7379472334386467536924)) (node (node (lf 18143888187405) (lf 126452293746746) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613973) (lf 1130525563669954602) (lf 1613973) (lf 1613973)) (lf 3522875) (lf 8265105201110486532124)) (node (node (lf 1062952877763674252) (lf 1008916274136957000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 140752589668560) (lf 3221536776) (lf 140752589668560) (lf 140752589668560)) (lf 774702707851493400) (lf 8486403088396713525292))) (node (node (node (lf 2483101701) (lf 98964100300852) (lf 2483101701) (lf 2483101701)) (node (lf 5033730115) (lf 126452293746778) (lf 5033730115) (lf 5033730115)) (node (lf 8523817079) (lf 7674539171474529533974) (lf 8523817079) (lf 8523817079)) (lf 819738703521300504)) (node (node (lf 29139004497941) (lf 1080963973644107830) (lf 29139004497941) (lf 29139004497941)) (node (lf 13826089098) (lf 1130507970141470742) (lf 13826089098) (lf 13826089098)) (lf 3162391) (lf 7896026204447548293148)) (node (node (lf 999903581552459926) (lf 105559156686912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076798001593970114710) (lf 1130525565817438282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490121) (lf 1008892086491807772)) (node (node (lf 12282405043) (lf 1035937873914544200) (lf 12282405043) (lf 12282405043)) (node (lf 1603336999258325028) (lf 936856480001851400) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1008892087498440732) (lf 1080958476085837868))) (node (node (node (lf 1155211) (lf 1080963973643714614) (lf 1155211) (lf 1155211)) (node (lf 55530236715013) (lf 125352782266468) (lf 55530236715013) (lf 55530236715013)) (node (lf 3080313) (lf 891795194289455126) (lf 3080313) (lf 3080313)) (lf 900803494398197784)) (node (node (lf 1252047979033059346) (lf 1008916274136809530) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 6375989319) (lf 1130525562596212762) (lf 6375989319) (lf 6375989319)) (lf 3178789) (lf 85769020981276)) (node (node (lf 15235113123) (lf 105560230543424) (lf 15235113123) (lf 15235113123)) (node (lf 52232909840411) (lf 891794094777597960) (lf 52232909840411) (lf 52232909840411)) (lf 3375461) (lf 819749694074175532)) (node (node (lf 34638307581975) (lf 126450683035724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581)) (lf 109960223211592) (lf 8264961099116549947444))) (node (node (node (lf 1187975) (lf 900819988146356278) (lf 1187975) (lf 1187975)) (node (lf 12027736550504854511682) (lf 16844619784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 3195139) (lf 891806189405683744) (lf 3195139) (lf 3195139)) (lf 1080947480969560088)) (node (node (lf 1253525) (lf 123151745499194) (lf 1253525) (lf 1253525)) (node (lf 12396716473473078771788) (lf 138002668584996) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3244337) (lf 8265042150715703230492)) (node (node (lf 58827831861283) (lf 105561572966464) (lf 58827831861283) (lf 58827831861283)) (node (lf 12913288357932669026382) (lf 891797393312530440) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3408249) (lf 94565114003500)) (node (node (lf 1414164371814629402) (lf 126451891093580) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8523751527) (lf 936825693676011532) (lf 8523751527) (lf 8523751527)) (lf 1080987064931844192) (lf 864790089602433076)))) (node (node (node (node (lf 1335429) (lf 1026919677798481972) (lf 1335429) (lf 1335429)) (node (lf 864796144030826654) (lf 1035951066443415642) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1666396739890462770) (lf 936830091722522644) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774702706844860440)) (node (node (lf 1812127763) (lf 100064014581814) (lf 1812127763) (lf 1812127763)) (node (lf 1646791) (lf 137998641709076) (lf 1646791) (lf 1646791)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301)) (lf 8486276978811053899804)) (node (node (lf 103914386137229) (lf 131949851967546) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834326425623) (lf 138002668585008) (lf 47834326425623) (lf 47834326425623)) (lf 3375425) (lf 8855401011470265925660)) (node (node (lf 62126769446957) (lf 109959216578632) (lf 62126769446957) (lf 62126769446957)) (node (lf 6778806339) (lf 122052099227656) (lf 6778806339) (lf 6778806339)) (lf 83571944030232) (lf 94564040409132))) (node (node (node (lf 4630618117) (lf 1008905281033994292) (lf 4630618117) (lf 4630618117)) (node (lf 13356277955) (lf 131949449314394) (lf 13356277955) (lf 13356277955)) (node (lf 8523800679) (lf 882787994900365334) (lf 8523800679) (lf 8523800679)) (lf 1026904284635545624)) (node (node (lf 12147925139) (lf 1080963974583681078) (lf 12147925139) (lf 12147925139)) (node (lf 5436448843) (lf 1130517865746268182) (lf 5436448843) (lf 5436448843)) (lf 3293463) (lf 8486322014807327686684)) (node (node (lf 53330676293657) (lf 105560230428736) (lf 53330676293657) (lf 53330676293657)) (node (lf 15101255881) (lf 76967961526280) (lf 15101255881) (lf 15101255881)) (lf 3178833) (lf 1026906485001322524)) (node (node (lf 12282388627) (lf 1080973869785677896) (lf 12282388627) (lf 12282388627)) (node (lf 1892455) (lf 999907975236206600) (lf 1892455) (lf 1892455)) (lf 1035922481624170540) (lf 1008900882584829996))) (node (node (node (lf 1155085) (lf 864791190053584950) (lf 1155085) (lf 1155085)) (node (lf 15369543813) (lf 1080990362460094566) (lf 15369543813) (lf 15369543813)) (node (lf 2105581) (lf 7305793441184017317910) (lf 2105581) (lf 2105581)) (lf 900803496411463704)) (node (node (lf 6715326495144419672198) (lf 109959216431162) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14027448519) (lf 138001460477984) (lf 14027448519) (lf 14027448519)) (lf 3162407) (lf 7379562406379015110684)) (node (node (lf 55528894341157) (lf 1008911876761583680) (lf 55528894341157) (lf 55528894341157)) (node (lf 794701) (lf 82465519747080) (lf 794701) (lf 794701)) (lf 3457383) (lf 7896026213243641315372)) (node (node (lf 11437512780695877238806) (lf 8456454220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876169) (lf 675616912335618060) (lf 1876169) (lf 1876169)) (lf 123154362794060) (lf 819754096281436212))) (node (node (node (lf 1302667) (lf 963870381587398710) (lf 1302667) (lf 1302667)) (node (lf 8486430125394151096454) (lf 138001460477960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3260675) (lf 999906875724562464) (lf 3260675) (lf 3260675)) (lf 1008889887468552216)) (node (node (lf 1270064574820999186) (lf 131948912263226) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1008921229322158224) (lf 138001460477990) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391797) (lf 8855337961075482624028)) (node (node (lf 783720904639398026) (lf 1035937872303718472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123160269340830) (lf 3221487624) (lf 123160269340830) (lf 123160269340830)) (lf 3506553) (lf 864785691555921964)) (node (node (lf 12953559213) (lf 8456585292) (lf 12953559213) (lf 12953559213)) (node (lf 8523702351) (lf 8191246158425383026700) (lf 8523702351) (lf 8523702351)) (lf 126452897874022) (lf 864790091615698996)))) (node (node (node (node (lf 1597579) (lf 98964100186164) (lf 1597579) (lf 1597579)) (node (lf 175926223028272) (lf 123153758814298) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023603) (lf 936830091722620948) (lf 2023603) (lf 2023603)) (lf 810731500911099928)) (node (node (lf 10403094675) (lf 1008906380142968886) (lf 10403094675) (lf 10403094675)) (node (lf 1663051) (lf 1130512368053829652) (lf 1663051) (lf 1663051)) (node (lf 3211535) (lf 8191246189211708604484) (lf 3211535) (lf 3211535)) (lf 810733700873879580)) (node (node (lf 846763051944411276) (lf 8265042170506912530496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12618104422856248672278) (lf 1130514569895690302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522881) (lf 85769021243420)) (node (node (lf 1369155863667154988) (lf 1008916274808094792) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15369789635) (lf 999892582073188360) (lf 15369789635) (lf 15369789635)) (lf 1026904286984699928) (lf 94566053675052))) (node (node (node (lf 13221601413) (lf 1035926878798266420) (lf 13221601413) (lf 13221601413)) (node (lf 13624729795) (lf 1026943868396666976) (lf 13624729795) (lf 13624729795)) (node (lf 7986798647) (lf 765694402843934742) (lf 7986798647) (lf 7986798647)) (lf 83571339903000)) (node (node (lf 12147990677) (lf 105559156588602) (lf 12147990677) (lf 12147990677)) (node (lf 1695823) (lf 137999044362266) (lf 1695823) (lf 1695823)) (lf 3244315) (lf 819740902544556060)) (node (node (lf 1335331) (lf 8412679173491640680512) (lf 1335331) (lf 1335331)) (node (lf 1646745) (lf 882782497342062600) (lf 1646745) (lf 1646745)) (lf 3490135) (lf 85769960898588)) (node (node (lf 169328347856932) (lf 1008923970718318668) (lf 169328347856932) (lf 169328347856932)) (node (lf 7986798631) (lf 5682263784414951669772) (lf 7986798631) (lf 7986798631)) (lf 1008906381149601846) (lf 1035922479409578028))) (node (node (node (lf 95118293082253) (lf 864791192066850870) (lf 95118293082253) (lf 95118293082253)) (node (lf 56629748359235) (lf 131949851967594) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523604031) (lf 8191246163922941165590) (lf 8523604031) (lf 8523604031)) (lf 1026904284635693080)) (node (node (lf 1253401) (lf 125351037075514) (lf 1253401) (lf 1253401)) (node (lf 14966972615) (lf 138003608223776) (lf 14966972615) (lf 14966972615)) (lf 3309863) (lf 8412580074508629049372)) (node (node (lf 10773348923200854310916) (lf 8855464081656258527296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1826911) (lf 82466593488904) (lf 1826911) (lf 1826911)) (lf 3285391) (lf 819749698637578284)) (node (node (lf 1581239) (lf 1080987063388209228) (lf 1581239) (lf 1581239)) (node (lf 1630361895557480490) (lf 7305586270103599759372) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008923973335646294) (lf 98961147248692))) (node (node (node (lf 1433735) (lf 1035927976699068470) (lf 1433735) (lf 1433735)) (node (lf 1646665) (lf 138002668584968) (lf 1646665) (lf 1646665)) (node (lf 3449251) (lf 891820483057057828) (lf 3449251) (lf 3449251)) (lf 1035911484293300248)) (node (node (lf 85772310036618) (lf 123153356161082) (lf 85772310036618) (lf 85772310036618)) (node (lf 1728595) (lf 138002668584998) (lf 1728595) (lf 1728595)) (lf 3408183) (lf 85767947386908)) (node (node (lf 1417261) (lf 109959619117128) (lf 1417261) (lf 1417261)) (node (lf 1843297) (lf 111055640723464) (lf 1843297) (lf 1843297)) (lf 3416479) (lf 864785693569187884)) (node (node (lf 12684992669) (lf 117655797973078) (lf 12684992669) (lf 12684992669)) (node (lf 1648386740367179854) (lf 7305586274501646270484) (lf 1648386740367179854) (lf 1648386740367179854)) (lf 7379400274593406222360) (lf 900818886621462580))))) (node (node (node (node (node (lf 286739) (lf 8486403092794760036404) (lf 286739) (lf 286739)) (node (lf 69823216705591) (lf 8855464093750886432854) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248952529) (lf 7674539170375017906196) (lf 17248952529) (lf 17248952529)) (lf 702645111867277336)) (node (node (lf 7600842271574581133446) (lf 8412679167994082541622) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1477224663142154308) (lf 137998104838156) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3178761) (lf 936856480001851430) (lf 3178761) (lf 3178761)) (lf 1080947481909264408)) (node (node (lf 2214830107) (lf 126450951569466) (lf 2214830107) (lf 2214830107)) (node (lf 1728707) (lf 1130512369530224682) (lf 1728707) (lf 1728707)) (lf 3391803) (lf 1080949679992700956)) (node (node (lf 103365704237196) (lf 8855401035659521736776) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101321425) (lf 107756703219720) (lf 15101321425) (lf 15101321425)) (lf 3506559) (lf 900814489514475564))) (node (node (node (lf 1089541) (lf 1026919677798596660) (lf 1089541) (lf 1089541)) (node (lf 140750441922748) (lf 126450951569498) (lf 140750441922748) (lf 140750441922748)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763)) (lf 8412535036313332006936)) (node (node (lf 7748434236364146507923) (lf 1026920779055136822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12175328519692063694914) (lf 137998775926806) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3195157) (lf 7084369465202851627036)) (node (node (lf 12819095703) (lf 900825486644019264) (lf 12819095703) (lf 12819095703)) (node (lf 14430036119) (lf 1130517868967493702) (lf 14430036119) (lf 14430036119)) (lf 3342663) (lf 8486511165991677591580)) (node (node (lf 3557187603) (lf 1026930674659786824) (lf 3557187603) (lf 3557187603)) (node (lf 1876069) (lf 891817184522125320) (lf 1876069) (lf 1876069)) (lf 819740903416971292) (lf 1008900880974168108))) (node (node (node (lf 1188989885655097348) (lf 100061598400566) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 55530236715075) (lf 8855473108646722584676) (lf 55530236715075) (lf 55530236715075)) (node (lf 25233924214) (lf 936831191234166806) (lf 25233924214) (lf 25233924214)) (lf 864774699392434200)) (node (node (lf 47832447000599) (lf 109956263641146) (lf 47832447000599) (lf 47832447000599)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (lf 3211553) (lf 1008892084880883740)) (node (node (lf 3422871587) (lf 963875881829974080) (lf 3422871587) (lf 3422871587)) (node (lf 6107586587) (lf 81366410756104) (lf 6107586587) (lf 6107586587)) (lf 3318163) (lf 7896017206044386557996)) (node (node (lf 103366241173652) (lf 117656200593484) (lf 103366241173652) (lf 103366241173652)) (node (lf 16577781959) (lf 7010429357724455305228) (lf 16577781959) (lf 16577781959)) (lf 1008911878707740736) (lf 7379517383576880857140))) (node (node (node (lf 774704907479523466) (lf 8265042165009354391606) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12027664488512367419458) (lf 137998775795720) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 141303352131776) (lf 107756703236128) (lf 141303352131776) (lf 141303352131776)) (lf 83571340050456)) (node (node (lf 1261025489527685140) (lf 8456339514) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 62127843418185) (lf 138001863180324) (lf 62127843418185) (lf 62127843418185)) (lf 3309867) (lf 900805692481929244)) (node (node (lf 1324114369164140578) (lf 105561170198592) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 69825364451415) (lf 999881586956746760) (lf 69825364451415) (lf 69825364451415)) (lf 3391859) (lf 94564040261676)) (node (node (lf 105565331554456) (lf 125352782102604) (lf 105565331554456) (lf 105565331554456)) (node (lf 7584178279) (lf 855760899175350284) (lf 7584178279) (lf 7584178279)) (lf 9060565082) (lf 1080962874132086836)))) (node (node (node (node (lf 1106053) (lf 963869282075770932) (lf 1106053) (lf 1106053)) (node (lf 105565935550638) (lf 1080981566367072342) (lf 105565935550638) (lf 105565935550638)) (node (lf 811091) (lf 936830091722489876) (lf 811091) (lf 811091)) (lf 7379472332187444281368)) (node (node (lf 1812111379) (lf 963870384271835190) (lf 1812111379) (lf 1812111379)) (node (lf 13490512069) (lf 1130485979774369812) (lf 13490512069) (lf 13490512069)) (node (lf 3293449) (lf 891820483057057840) (lf 3293449) (lf 3293449)) (lf 774704902915325980)) (node (node (lf 86322065875085) (lf 131948912394298) (lf 86322065875085) (lf 86322065875085)) (node (lf 14094467220) (lf 138001460478000) (lf 14094467220) (lf 14094467220)) (lf 3244351) (lf 8412679153700431380508)) (node (node (lf 1062952877763674252) (lf 1026930672914874440) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1859683) (lf 107756703236104) (lf 1859683) (lf 1859683)) (lf 810731504870522904) (lf 900814490588217388))) (node (node (node (lf 4630585349) (lf 98964502954036) (lf 4630585349) (lf 4630585349)) (node (lf 5033746499) (lf 131948912394330) (lf 5033746499) (lf 5033746499)) (node (lf 8121147495) (lf 82465788264470) (lf 8121147495) (lf 8121147495)) (lf 900803493190123544)) (node (node (lf 10182728842672787832836) (lf 100063612059702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13624688778) (lf 1130511268676403222) (lf 13624688778) (lf 13624688778)) (lf 3211543) (lf 819740900128636956)) (node (node (lf 35736342732825) (lf 1008911876090331200) (lf 35736342732825) (lf 35736342732825)) (node (lf 1843415) (lf 1130525566220091472) (lf 1843415) (lf 1843415)) (lf 3195211) (lf 1008892086894460956)) (node (node (lf 12148170915) (lf 1080973869248757832) (lf 12148170915) (lf 12148170915)) (node (lf 1603336999258325028) (lf 999906875724562440) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94567060308012) (lf 94566456442924))) (node (node (node (lf 1269899) (lf 100063611666486) (lf 1269899) (lf 1269899)) (node (lf 13490495683) (lf 1080990361923174502) (lf 13490495683) (lf 13490495683)) (node (lf 2105595) (lf 936831191234248726) (lf 2105595) (lf 2105595)) (lf 8412616101106624823320)) (node (node (lf 118207768879251) (lf 1026930672914726970) (lf 118207768879251) (lf 118207768879251)) (node (lf 647239) (lf 16844636192) (lf 647239) (lf 647239)) (lf 3195173) (lf 1080949679992553500)) (node (node (lf 55528357404707) (lf 1080969471202115648) (lf 55528357404707) (lf 55528357404707)) (node (lf 794715) (lf 936830091722391560) (lf 794715) (lf 794715)) (lf 3391845) (lf 7084369473998944649260)) (node (node (lf 65424633159703) (lf 7114276940) (lf 65424633159703) (lf 65424633159703)) (node (lf 1974503) (lf 7674512144379207122956) (lf 1974503) (lf 1974503)) (lf 1008916276754251848) (lf 8486322028001467220020))) (node (node (node (lf 1302673) (lf 8855337975369133785142) (lf 1302673) (lf 1302673)) (node (lf 127008023060679) (lf 16844636168) (lf 127008023060679) (lf 127008023060679)) (node (lf 3219847) (lf 108856349163552) (lf 3219847) (lf 3219847)) (lf 83570937511960)) (node (node (lf 1269787) (lf 125351037190202) (lf 1269787) (lf 1269787)) (node (lf 12396716473473078771784) (lf 138003608223780) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3260721) (lf 8412616103305648078876)) (node (node (lf 1342104577746755618) (lf 963880277192048712) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12913288357382577635406) (lf 936833390257324040) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3424633) (lf 1080958476085575724)) (node (node (lf 1414164371814563866) (lf 126452293746764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8523751503) (lf 891789696731234316) (lf 8523751503) (lf 8523751503)) (lf 123154362990688) (lf 7896071253637961613364)))) (node (node (node (node (lf 1204359) (lf 1035926877187440692) (lf 1204359) (lf 1204359)) (node (lf 105015575691422) (lf 123152416637018) (lf 105015575691422) (lf 105015575691422)) (node (lf 2056439) (lf 891794094777745428) (lf 2056439) (lf 2056439)) (lf 774702707247513624)) (node (node (lf 3422740499) (lf 8412724203990356328502) (lf 3422740499) (lf 3422740499)) (node (lf 14027399365) (lf 1130496974890811412) (lf 14027399365) (lf 14027399365)) (node (lf 3260685) (lf 7674728344649111994430) (lf 3260685) (lf 3260685)) (lf 8855211860285916020764)) (node (node (lf 86321998758028) (lf 8456699962) (lf 86321998758028) (lf 86321998758028)) (node (lf 52232641372183) (lf 138003608223792) (lf 52232641372183) (lf 52232641372183)) (lf 3408193) (lf 963856090620674076)) (node (node (lf 167130062790700) (lf 109959619231816) (lf 167130062790700) (lf 167130062790700)) (node (lf 6778806307) (lf 93461709930504) (lf 6778806307) (lf 6778806307)) (lf 963853892201398296) (lf 1008900880974053420))) (node (node (node (lf 2483200005) (lf 8486529193584326639668) (lf 2483200005) (lf 2483200005)) (node (lf 13624713411) (lf 131949851967578) (lf 13624713411) (lf 13624713411)) (node (lf 8523800663) (lf 891795194289324054) (lf 8523800663) (lf 8523800663)) (lf 83569997725720)) (node (node (lf 10537345173) (lf 100064014827574) (lf 10537345173) (lf 10537345173)) (node (lf 5167996997) (lf 1130525562327777302) (lf 5167996997) (lf 5167996997)) (lf 3490073) (lf 819740901202378780)) (node (node (lf 1297071879269613592) (lf 1080969471202000960) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 15101255833) (lf 76968229961736) (lf 15101255833) (lf 15101255833)) (lf 3342673) (lf 1026906485403975708)) (node (node (lf 819754100241744018) (lf 1080973870188331080) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6913024071) (lf 936859778536783880) (lf 6913024071) (lf 6913024071)) (lf 94567328989228) (lf 1008900882987483180))) (node (node (node (lf 42334217805837) (lf 8412580088802280210486) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026930679425286276) (lf 1080990362862747750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2105533) (lf 7674728322658879438870) (lf 2105533) (lf 2105533)) (lf 900803496814116888)) (node (node (lf 7895918115861830975622) (lf 109959619084346) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14966989007) (lf 138001997414432) (lf 14966989007) (lf 14966989007)) (lf 3211559) (lf 864776895462899740)) (node (node (lf 55528357404677) (lf 1008911877701107776) (lf 55528357404677) (lf 55528357404677)) (node (lf 794653) (lf 82465788182536) (lf 794653) (lf 794653)) (lf 3391851) (lf 8264961094718503436332)) (node (node (lf 12819292311) (lf 1026943867054456908) (lf 12819292311) (lf 12819292311)) (node (lf 1974473) (lf 6272568601973985820684) (lf 1974473) (lf 1974473)) (lf 131950455947340) (lf 819754096684089396))) (node (node (node (lf 1433739) (lf 100061598548022) (lf 1433739) (lf 1433739)) (node (lf 8486466154191170060422) (lf 138001863180296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 3293443) (lf 936857579513495584) (lf 3293443) (lf 3293443)) (lf 8486529178191163850776)) (node (node (lf 1270064576834265106) (lf 8456454202) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1080978823360086160) (lf 138001863180326) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3424565) (lf 900805695434719260)) (node (node (lf 95669055742090) (lf 109958276939848) (lf 95669055742090) (lf 95669055742090)) (node (lf 123160269275294) (lf 104457765650440) (lf 123160269275294) (lf 123160269275294)) (lf 3539321) (lf 864785692495446060)) (node (node (lf 12953559197) (lf 131949449314380) (lf 12953559197) (lf 12953559197)) (node (lf 8523669583) (lf 8191291194421656813580) (lf 8523669583) (lf 8523669583)) (lf 9060728938) (lf 8855301945472603127860)))) (node (node (node (node (lf 1335443) (lf 98964502839348) (lf 1335443) (lf 1335443)) (node (lf 175926223028256) (lf 125351439925338) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056419) (lf 7305766418486741418004) (lf 2056419) (lf 2056419)) (lf 8486313005409049673752)) (node (node (lf 10403111059) (lf 1008906380545622070) (lf 10403111059) (lf 10403111059)) (node (lf 50033081294923) (lf 1130514567077117972) (lf 50033081294923) (lf 50033081294923)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303)) (lf 8264952078723155656732)) (node (node (lf 103364630315148) (lf 8412616123096857378880) (lf 103364630315148) (lf 103364630315148)) (node (lf 12618104419007622332438) (lf 1130517868430622782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3547567) (lf 1080949679992815644)) (node (node (lf 167133284139057) (lf 1008916275747618888) (lf 167133284139057) (lf 167133284139057)) (node (lf 15369789603) (lf 107756703318024) (lf 15369789603) (lf 15369789603)) (lf 1035911486239457304) (lf 94566456328236))) (node (node (node (lf 13221666949) (lf 98964503085108) (lf 13221666949) (lf 13221666949)) (node (lf 14161600707) (lf 1026943868799320160) (lf 14161600707) (lf 14161600707)) (node (lf 7986667575) (lf 82466593603606) (lf 7986667575) (lf 7986667575)) (lf 7379562404179991855128)) (node (node (lf 12147925125) (lf 1026926274868150330) (lf 12147925125) (lf 12147925125)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (lf 3277083) (lf 864776894657544220)) (node (node (lf 2617548835) (lf 8486466149786613104704) (lf 2617548835) (lf 2617548835)) (node (lf 123159665246360) (lf 891789696731021320) (lf 123159665246360) (lf 123159665246360)) (lf 3178845) (lf 85770363551772)) (node (node (lf 169328347856916) (lf 1026938369496236108) (lf 169328347856916) (lf 169328347856916)) (node (lf 6912794663) (lf 666609712812425228) (lf 6912794663) (lf 6912794663)) (lf 1008906381418037302) (lf 1035922480751755308))) (node (node (node (lf 95118293049477) (lf 864791192469504054) (lf 95118293049477) (lf 95118293049477)) (node (lf 47834058006599) (lf 8456700010) (lf 47834058006599) (lf 47834058006599)) (node (lf 1720444884563509310) (lf 855768595756744730) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1035911484024651800)) (node (node (lf 18143619768341) (lf 126450682921018) (lf 18143619768341) (lf 18143619768341)) (node (lf 999913480378728646) (lf 16844636196) (lf 999913480378728646) (lf 999913480378728646)) (lf 3162411) (lf 8486367050803601473564)) (node (node (lf 56628540137507) (lf 1026926276613275712) (lf 56628540137507) (lf 56628540137507)) (node (lf 53332690034775) (lf 855766396733407240) (lf 53332690034775) (lf 53332690034775)) (lf 3309935) (lf 864785690750566444)) (node (node (lf 1499289) (lf 123153356161100) (lf 1499289) (lf 1499289)) (node (lf 16175177957) (lf 7674521151578461880332) (lf 16175177957) (lf 16175177957)) (lf 1035945571099918422) (lf 963869282075623476))) (node (node (node (lf 1695879) (lf 100062672289846) (lf 1695879) (lf 1695879)) (node (lf 44535120453701) (lf 138003608223752) (lf 44535120453701) (lf 44535120453701)) (node (lf 3482023) (lf 936856480001851428) (lf 3482023) (lf 3482023)) (lf 8855473066865280729112)) (node (node (lf 86871821664394) (lf 1035953265466703930) (lf 86871821664394) (lf 86871821664394)) (node (lf 6107619411) (lf 138003608223782) (lf 6107619411) (lf 6107619411)) (lf 3424567) (lf 1008892084881031196)) (node (node (lf 26941055131685) (lf 963880277460566088) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510338081) (lf 114354578259976) (lf 6510338081) (lf 6510338081)) (lf 3359103) (lf 8855301941074556616748)) (node (node (lf 1564735) (lf 117656200626262) (lf 1564735) (lf 1564735)) (node (lf 1974385) (lf 7674521155976508391444) (lf 1974385) (lf 1974385)) (lf 702645109854011416) (lf 7896107282434980642868))))))
set_option maxRecDepth 524288 in
private def p20601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c2458682cb069a01ac24d849f08d611cc27484d900ce05840e4820f0432067c1f683e71465019e09f8ae080af049c6768ad307f2330c2ad85b51ab22bc45868abf16120b4402b806b19d6127c10c8473041e13640e4816480af049c2ad8b0d069a01ac0be849d093e11bc23984bb0a5e13640b281630392001c0058561042e03d415280770202015c0338a888b6b049c1fc855b19da2b4c2da87a907b633cc55e8a5315fd33ce0a28d4102e2135c52bc57b09c1294e56983f9024e16d43d483db02d2114c228834d149f06243d547a9824e156c6618afb165a05141688d188b6b156c661817f0b6a0b2c52b471b811201922dacafb165a35041688cf28ab70b7469a43f9824e33b45698451089e107c20b83c90e3616d43d4817f14a6293c2048d3707f20f6c57543f99aca289c1fc855b08e613646a08abd06922bea529c17f121a05ac52983ef14af01ac24f847309b2350456f4a4f9a26293a3d4c5b50e36105c20f83c9024e33b45698451089e1ea455e81451a82135426b846b08de13a4270817107b62b2469b84091596100448447a988a21c6c2da8417083e0f24569844f1aea10243d48d6114ae100457e8b27028a0b3c68c4ce987d228b252bc04d149e295c1fa82ad010a33a26b0cd651ac135d638d85b5082e107c1e48ad31a6e35943d48d6195f6051468c47a987b60d2451345b58e36105c20f83c9024e33b456984531a1e046c6b987a90302358404285b48f5334b454345b58b6a1ea43b587bd0d2a0f6c07882ad159135ce15e8d651ae3014c1564d618f7a1efc1f48ce88e37105c20f83c9024e33b46ac8af1160e29c41678d61151200a4290828305022c2c58282ab16122a2455f845302362b440828d710e720a8438d4d71820a01ac02d849b0af212426b0cd711ab229c4583804d1ac20a0c1408b0b160a022401e80649ae335642298451031135be18681189adb04fc6b5ccf302c5243648683e9120d148601484790092058c243800b08d614841344d6980a6359e16982ac9a6f0b4c69b4d6585960b3c5924d2d99e63502292c52708f701ac23d84a488f3135426e846b08f2121c2928d2c9ac335645788b0714e20b3c6b080851a6e2c2411782690a4214942358479090e13740248d638006058a6b0c1271abf085c6aec1c91ab733cc0b24d59824e064c0eb82169aaf2c1c53882cf1aab01ac24d849f08d611cc24385231a5b34b40244d538ad2148a674c12704260864674819e9aa313742a385249a9f0b3c0354909949e24240b5819a9a8b35141628401149e24246a6c16b1a9733a40cd4d4988d6351e24d806a9a8b2bf45938d41059e137423c852504d209ac117831116560b6c1bd4d43827a05ea6a0c14502c534fe1df822f04d934f619382789a7705f40324d37809a0ab2689c16b12112b4e2dc8d13024e2b4a689caf31a262c0469d807d010a34dc0a285b919da2b0469e8163076a0efc5888cc3162601ac1ed849d08de14bc69a8b17069a28cc15383ed045228bc1eb82749a7b16e46794d3b95e6344c58081450b72085c0e48cf89a27064c6894d39803e05ea69bc5b915a534d6195837a8b730b2c1678b1319862c422dac5b90b6e0fc42da4ad395a62b8c5398d25155534be6618b288003011400080c892d734bc1628a7c89d715ec27549658ad212c24b1c96b12ca0fc44b14d33896215a424f4d31997a0322697ca7d033b01ac20084a3033a13c623c84f09a5b00141344d2b809a0192694c3f10e91349e2bc84ac9a4b00b4691c0e319cb01140358ce5090d34862ae84be9a3f05c42708d1d88de346e24e806a95cf2b9c536828115d134660358ceb093e0864239820f09b207240b04d17809a018a67eccfd09a934562bc84d49a27085c0ee82129a2315ec25d4d0f88a611440c84d0d8af61272685c4c5027103ee02780fa9a130254035849b093a127c235846f08e6131425d84b1027203d41af80ca9a0f048c1084d0580020112681c0c91a03011467fc4ad19fb15e42434cfb8af6129a678c05119e133e6679816099ef127c0354cb980a632e267ac47909b9155e2be855699e713740358479094533c60c9817699db013c6764cef828a0582676c09f01fd33ae0cb8ce980d6339e2748ce58af2126a671c03b00c11586037850380e2085a23fc47f0ac1084602780fe841f0844040820e8907120c2814cc999921412670c259071e0f2266fcccd090a15fa66ec42f088d336e216845e998b33142824cd9834a335e22581bf19ab15b427ac57d09e911f62b7847d0a32087229cc539090b12142b5844a99a710ec131831a99a302a40df4ccf885a112a666c43908bd332e09a821e8a2b121428a821e89f7160427d4cc98b0213ca663c1a3037d12de06381d28903120425b4cc58b0215aa2a4c47d09fe074a27bc5810a710ca62b884f6863b031c18e42fb8ade15c42a442f385e601cc17d40a786560ca40534cc380a60b6411e82b0998313542bc84e8997f07d422d4cbd8aba12ca65dc04305b209ca65cc2db056115062bc854086eb29ec1a68a7e8557014c11b82aa85170b54021828b046a09d21b8c37501060dc2155c2d3055532de0fe845a996b07dc22d4cb388920eac658c56d0a9f15f42a74caf8b0215fa656c431089532ae219844a99530fac0354ca7832a100a652c1a9040207aa651c2e705d6277a650c263050d) (ReplayFast.packedGroup 6 0x76442545c382fa1f44581817f15c911be2b4848b0089019656081ef0b8605f42378071157605fc0c28abf150605e400a806488df07bc2e1817d02ee11bc55f4363886e0d8c22f45f7834a06f20f7c1ef0bee015c0be87d116062b940bf8b0e95cf0af415882cb16391f460278ae68bf3048c10b45f783de015c56141ef82fa338c0f781c9040e08042fc85f712d21f4455f817902ee007c0408abd039a079406a8aa08fa317e40be8aeb0fa22b9e0bc8177003e020410847d19552073457841ef83de14142c0856b15ce080c3e84ae799c607fc5738aeb1a1d22be09e81788fa31f440ee8969199e259a3e8c8b1199e22ba0f7c1ef03fe338c0f881a9034a343c5758ae704061f443fa81db10b1343e0be8abf00a205e40bb801500e22aec560818500ca2a0a671cce3157605fc5604ce383fe338c103820112d233c6229844f044d338e57581ff15ce080c6714ced885a293a671caeb08a6113c576822710b12bb6211841703b12b9e211841703b222c20f7c1ed03de06a4573805714e92b9e02b8ac315aa2bac55680e315cd2bae0908cec95cf2b8402284870af213546778af495b7013c56d4ae1809e00a40158a8b15362b6e04e810f01f91f460ee81e10fa12b4e0d4820703d92a4e07180e1152515fe2c0857f19b512160d281ed090a1412557cabf07b62b221bac37514d10ee616682c907712a16037807519c5075e020812703ae0352529cd310942136c03583f702cd291e5848cc3160d24566778165077e2c1a41fc56909b11c6e5548a9714e21a1e07080c88a43132423cc569091511ce53d8cc314f111ae1ed8afa877b0b2c16783b995f6330c57c43b780d634cc066407786220c5c1bd8afe80af0ee41db8afb00ae01da1dcc3b9076e015c56983bd19862acc5758a7b027e00b423c847303360f9c235447389da11cc245871a88f305f40bf8cf116110ef61db805715a61144227841f082e0f241de868715d62ba453682cf077e14842048aed08020a0c4d5847907aa058c0b28a4714aa05240e78cb28a4329b45748d3705562a1457385208d0f015c1db83bd027e1a1c53d8067005a11ae0b184d508d6121c38dc04501c62b62343c057076e0ef441f83b908a2113c38d83bf07ce0fc453c8687121335a4204468792121a1a38dc13f082e107c1e4816309aa11ac243871b14f200b4022890981c62b5a38dc2cf09aa11ac27480530e36359c5698451089e102453e8401033624240be8cf114e11c6e26a846b090e00b423c80450506038c6b48ada877b2acc5528a67156204fc16783bf02c611e41418281156a0aac55743b995a60edc38d80570772294c48a8b0915f601440c9817702f6084c0be813d0779245610781c9083e105c66183c9122a064c5788b07059e2a361df8d5a922b330c0298421082e084c041812b05620cb4011817b122a2bc2529cab31552014c0c9817b0426008c04182b08e370edc02b83b90e362acc554805315191c6e1dc83b700ae2b4c20f84170e36014c66183c914a62bc4546c19302f6008c15881dd1513020c10b4a539986014c41f81dd14a602140c982b1160e08a416783bf115219f4063852504d9294e66180530842105c10b808302560ac4196802302f624565838b0d077e0c5c504471b96122bec028819302ee05ec0be813d03ba085c1dec12b1a320b4459643b9876e015c1dc8afb00ef2a9c5678cc300ee0b3c57c43b995a60edc02b83b902fe2a945758cc315d20b3c1de43b7922a0f6c38d83b705960ef4569496392c2258c1f68968907f07940ef820e877b051468c806b02fe126c24f846b08e613a426c8d4119de0ef40e481cb041e08640f0819f07da20fc52f81bd149f335422449158e360b2c48a8cf115a229c46928ae0922b114c22881891a1e01340be83b705962b4c0c9891502f51c6e1db82cb00ae2b4c38d8aa900a2064c0bb817b02fa245609e8d188e37114c228816907b60514552818902fe33cc0b887c107da13ae27084eb033516d60158044876f2b3c02b8aa7059601de5378d2515bd015e6ac805680cf2bec1df8b2480af015c5698451089e019c03b83b715f6014c6618af9059e16d41f383f10e36359c20444938af6124a38dcd4d122916d656985b519862be41678ad30e36352a3d4cd3708111c6e0bf8ade8b6b10041f68afd1a6e343c54381810f810ede02b807700ce2b4c1db8cc30f5205fc57543b7877e05145698b250b6a0edc1f98d1915a516d61df8ad303022a3469b8b27058a10046a3846b00d613a424f819f08e6086426c820f0a9b072467744df957a2b241df8cc3158d01de033812719da2b4c1ed8077157a0ee4237c17f15750fe6026871a877305141dbc17109be1384235846f09d2135c67781c9041e08640cb407780ce049c02b8ad303fe01dc1ed83b915fe156c57c83b707b60d24229845107f205fc52743b985960ed40208451089e0d3451983ed145e10241eb83b915f20b5469e43b9845e0a9c0cccd1d0a5d01de03383db00ae2b4c0ff83b900ee06640bf834907f328cc1f68a2f07a628c450f83ab19b632bc2a64199828a0f6c229845102e2137c270846b08de13a426b8cef0392083c10c819907da06243e0407780ae0ee41de806707b60b2c569834d14660fb451783d31462287c0a28d1902fe32ca033c12719da015c5698af1157e0efc5838cc30ab6)) (q (ReplayFast.packedGroup 6 0x13741de44bd85a2254425e84dd869a2c4a25dc44f08a6009c093822705a20ee40408075157a2b0c55c8ac1157e086c0bd813d0979122e2278453004e049c11382d10772122c55e8ac315722b040a2821b097912ce24384b2891f020c0408075053a0ac40118229046e05ec5828af1091e291a245c2d100d612742bd852f0976009c093808300ea0ab424544d5877e3502247c3bf1501122e168848b09aa2c741a683db091d135622e81e9068a23da245c48b15a9131e1ed88f289172b640f483db069a23ca013c209004e020403a8aa7156e122c68e84c7155205ec0118d6b010601ec1da83bf15620a5413a44c7804e082455b8d1d07722a846718ab3069a0f6c551806b093a15ec25d852f091f0a9c004810701e90826013812902562ab4551820904362aaa104c02702522a9c245812b0846105c0ec820902c62aac2458aad08a6113c1138a8307e612f2245c08100ea04f40a2817b15510826013812902562ab41dc8aa1154e0824211841703b2114c22784dd09aa151c2bc84a309d23464113819f19522a0a104c083010201d456e84dd09b2151c2b484a30a1e01ac10481e9155205ec01182b105962aca013c0270916131c0e6848f09ba151c251806b0a230b2c1678ae089df144403544c780ae009c56a44bd80d6126c24f85790ad213a426c819f02c60ffc1f383b512c512ce13a827d009112662be85670829125e02c849909b9122e0138ace877b211c096c201040a23da079c85512a2081c45e4063894201aa013c057004d00a657b830d1529009e01384b5004e030c1dc812d00c6038c55e8af5012a00a45738a870202040c54a848b1509009e06183b9025a018c0138abd15ea00a454380f30202040c54a8a8502fa2bcc1de8cea891705f45798adf005a065c022847909d903ce1dc8abd00c6038c0408075026e03cc26581e90aba2bc4277817702fa065c579402987722af403180e3010201d4082813701e6132c0f4855d15e2125c0bb817d00520162079c095097a03ca013c453089e009c11384c6804f07340134063843212cc0e4820f1a6e073426380279a7a0ee45618095018604b40718027008e121c2bc84ad01960c441b8837d0915009e0378075004e00a40318a8a89170ee45618047091615a42648d0f0271170e0408075027a05142e14d3d81860ee4096827d1a8634f458f4d438506350c6a3c323163534f61dc8ac3012a030c09680e3010601bc69e80cb095a15e42628d0f02720df417a4d0f80de01d408181051536343c5454d3d86220e1c1b844c78772072410781cd15860254061812d01c6040469e8139099215a424584b1098e032c18883711a860e1c58f4d4384fa020c03d8283050a2c6c58c823504e534f61dc81c9041e07345618095018604b4071808300de0df41b88311019612b42bc8487098e09f41918b1b05060bd458f44c781c6012a25ec4bd097615a42bd84b1098e032c09c831106fa0dc269bc2190966072410780e30772114c57a8201040a18f469b80ed023134de1dc8abd00de01d43698103020a2a545438d0f8076018a259c0e3077212d455e8d0f0966157425083bd00d534d60168044896b038c00043b9824a12d41dc8afe9a470b2c5968cc3059e2ca229bc21b19d50ee625a8d31077214dc6918ace9a6300a40158a8715b62a52681c21b033d338e041807505592a061408268896b04945758a81096a2adc68e806b093e15a426c8add810201d467781611a862aa225aca81024a020c03a800101c62b7424784dd0a8e338a247c08100ea33bc0b08d4315a10006000854709ba058400380031a05000624784b50001211e44a8203108d2b8656c8cc315ad1446250855d0a212a06570853795d6049455b8d1d01de0194041807500d6126c2bc84911a622a040148d350a6e2a3c04e80fd020201640be82ad0fa22acc1ed8aa89a6b2bac6988a810052049455b8d1d19c934c65758125156e3474551806b093615e42438adb151e00ac07280449a3b0b241668ab319862ac2570c123039a2b8456a80e3008a121c2bc849b02460494590808300ea01ac16482ad1639346658781cd15553436006806b1a1a11b2273c54709cd149e28985269a272c040f48b0e8a6f038429b4d0f812a0322678c2030439338e251806b05920ab456c4aed8b06141e2be850695cf04dc0648965099113962ae84e49527084404e8aeb15262a3c29bc0e5154512662a384988a2b15bc28c447b88f614da282c5150a0915be2b8856e95cb128c03545b795862bac55643f781be06fa0f7c1a5037d019603280570b6e0fdc57581ef155a2b545738081010604945908ce3160605ec01182b115ca2c741648aec99c70b446784ae783de2b542db80ff003e00846718b0315ce33c6035849d0af613840b8814515e9338e5758aad02f6021457282ad163a0b2c576cd2514e9170e0bd8b0283df2bac229844f03de2bb467141ef8846105c0ec82190b8607bc4894ce3844e2a0e2e188c087ef015c229844f044e0fda2dbc45308a20144026818d0b6d0fde55c8057157a2b045618065043623044b4819719d6081c276856909b20fdc0b245c38b86080410389688b8722c4101885883df0814425406583de244c211841700ae019457585c3161e33c454188c08b87114c22785c3044e230266accd50379170e57589130846105c2e18a83840a) (q (ReplayFast.packedGroup 6 0xa41b781e909aa2bd21b7c417083e0f2413388f311ee0fc44784029882e107c12c83c9115e099c0148af5160601441df8a271ad628b409e83e900cf05e40be8d4a8053099c0028409082e107c12c83c900d612842ae8545093e15a4291891515e200a4033836f15fd00a604282d3005208bc57d491584ce105c20f8259079201ac24f856909b2126c2bc84e9115e24540288a2907fe352c0cf817d077a05e40e4813d02c128a620b841f04b20f241338a28922b096448a83bf11e2081c5164409882e107c12c83c9089e114457e840914530efc5738a28825b05ec0bb813d02fa04b2457c057000a2c5403584a1094615742a385450abe22bc58882d500862c3c1338027155a2c5c557829f08ba2c04188836d09c20df403883fd95aa0ffc1fe8293076a09e256ac2d505260be2457c06b093e15a4291800504ce2c5457082d700cd00161628057000a0b84227845108122b541338ae915ea2b742008ae300a20ed46a58d6b02fa22ba574c06b093615e4274800505c2113c228840904ce100451b88f515bf080c0cf4add96362c0c2008cc315bd04b6035849f0ad213641338ceb025a0582002c2e1089e11442048ad504ce2c3c5888add19862c4c5778aad162e11745748004955b009c556400580d6128c2a3855f094215742a2849d0af614bc24d8579090e099c22e836d07fa0bac174800495df01445798267010a0b740bd8b17027a11746b58ae994660f9c51b4ad585c2099c20f8417089e114412c840907922b8c56a8af3077e2b9e6748a2695c7100456a4ae184b2105c20f83c9161e2bcc58b845d077e28b256fcb1d07b628ba56ecd1311e623dc1f488f495af2c5c18b8aaa95ab28dc55bca2f07e228a2557caaf161d211e4238ab7157e2abc2634abf963e0b5458d4ab796160b5458344c796522c3466181e9098e2cb2557c1e908ba23da29ac1c915190dbe22e829f145a098c14d899685df15ec2974005800a0a92155c32701ad0aa6035849b0af2121c02480031ad50a7e22e836e84cf015c133426b80d634cc065426784ce0aac01382ef06f60a7c6a3426785de0aac16782670a4a019e1678259004e0dec1888377055208a4117837100ce2b64135437180a60ac2154c2cf004e0dec188837704da0efc55b426785de0aac013837b06220a0c1b88d4f059e096424f85690a46099c13582290552019a1b8c28305de0b3c155802706f60c44117852504cd0bbe14f82ab05ba0bbc02b8b1a85df0a7c15582d705de015c58f42ef85560b5c227845108122abc14182db05ba0af420f841707920dc4177806a86e3009c58980671a890bbe24f85690a46126c2bc8535050608bc2e18267077e0c44579837108020bba557c2ab05060b6c16e82bd010a01e4557817702fa2afc58984011a952abe57883bf1aad211e16b82dd164d0a7e15582ad0556009c55782bd06f62b5414f832316490a7e4238aaf03d20a7c15188e095ab009c15e8377058e0b0456b4aaf8556009c56a8349155e2c9256cc28315af0e1c5954005800a0122177c37d05dd2b5612c884706922bec543c0671a59211e1558847055b014c16d82ac908f0aac0138847155e3592423c2ab004e2a8c4238acf06922c942ad82dd150e2aca567c027155e2be2566c051093e15a426c849b0af213a4243802716222b340be8179003e04f40b08ae90392073469a8ab101ba0352566c19704362b5a423c05100d6127c2b484d90a46126c2bc8487004e096455f8afb00ce058c0b2813d0016000c0e481cd02f609b40228ab300fa0c444234abf80d6127c2b48523004e08bc0408029010a0dec1bb831104ce0a0c55bc38715f900a6028849d0af611b424d8579090e05ec09e8adf005a0034024808f050200a2040c22f00a201ac24f85690a46009c1df826d06220dec0428080955f0b74556c32306f52a8e035849f0ad2148c0138b0915e22a8c583855b05ba2a1c5544aa3804e08bc1df826d0b860c445858a8b85ae0dea543c37b012a073418883b6950b07340004a83812a07341db4a81828a258e1df8d6a908f037406d42ab868a211c6618b29059e2bfc1df82ab1986355459442ab99862ca4140828316460aac597456780a6159c11482ae90ab0efc6aa4847868a0d2459645c3857e08bc2b3c28304d11386028817b0032114c228805102ee021c04481908417117410544dd80d6126c2bc84bd890e012225dc0e1019512ce07180ca894b2abc032448b87b60a9a1dcc4a500d508261a488f2810305ec09e8d6a80eb339c0cf4027804e049c10483b909162bfc5908acd01022c340f48d2300e9123e6978b2c80eb02045868145010601d4035849d093e15ec2b484e10a4605cc1ed8b2d19860ac45948229046e0efc5408b228103020c040807b00ea05ec011813d05622bbc596802d059635ac03583b5077e126c59485790965122e013812708a6113c1688227091612ec035849f0ad2148c24784bd159e2bd457d8af308ba1372287c21b12a112f625e844f08a6049c113808100ea04f409f85c302f62b8c22e8ad11612137610d834d12a112f6168806b094215742a2849f0ad2136424d857909d2113c2298127044e35ac0b083bf0392143c22e84dd097a2b641a683bc8a1f0ed41688083010201ec03a8b1d16362c0c587834d02f605dc011817d04f6066c18883ed06dd137622e84bd0436) (ReplayFast.packedGroup 6 0x35a07cc04f01f103f602780fc84ef010c13b4279808609e2139c04304e5107e0008472881308f465d43fd800229fa1dec00114f90dbe0008a7886bf000453b4349800229ba19bc00114d90cd60008a6a85bf000453342d380560ac62da82ab89120a8e2bd84a7015d09ee0fa818884cf086c0cb4209809a34ea0c6c04304f503de07b817301ff139425f40fb87da289a04ec5130a6101de2bc84b880d733bc0c0849680cb06140198058805301dc07f80ef00ca2bac00084530846105c2278a7514e6089c535806b04361f440be81d919d60a8c014406b95d600045398a6714d6086c04e8a65011a037c07d812514fe0b24035849b093e15e42b484c5096204ec06480cb03920d7c07940fb80022bac53380fb020204dc26484cb0ad2157425884a1019601ac18882bd05920dec53f409d800229c4539845308a22b6c04e8a63031a08440c08777024a0d0c53f4177811a037c064407780ee04f60008a6880ef01dc040c00114e901d6035840100e901de07f8077010204a4211841703b2113c229822702790206000808114e501de000807714f503fe0008a7a80ef000403b8079010203fc535413d869203ca07fc00114de0b2c035849f0ad2148c10d800101fe0dec1888a8314ce156c69f8a7881ff0144000808505ae05dc0be896a8103113c2298227000229ac1ba8a7f043611744a84079800229ca03bc44f08a6089c03c800114e201dc53540798102344c104407783d2086c46088bd054222ea033c6a5040a1afa013c13f02c100162ae84aa8003015c002802700022b0c02780ff0042019c1578b1c80cf000400285b71586013c01380ff013a2a6c07085b5090e15e4256849b011601ac06582bd05920c441bd8b208003019c6618053000a009c03b8ac715f22bac07f809d000101de0338cc300a6009c2118417084201dc57580ff03b20084158807905a60b6c55a8afd165e0cb40e6845d062e223a03bc29d000a2af426f82cf00ee0dc411b8ac505020aa203bc00505a60b6c2048aca80cf01dc033804f004e03fc04e8aeb07fa01dc033826705961f44027802701fe02740458aeb00d6126c24f85790ad2121c258813d055634c455383bd15290aae035849f0ad2136424d857909d205f4002806503360f9c6b58165027e0734552413d95562a641b78af280cf00142458ac115922b1c55e82cb00a20014032806b0936127c2bc8569090e13641558aa1039a356c0b083e7027a019a155c0050556026c54885b501ca2ae2155c005055634d455d42ab804e010c06e82aa845f0c5c135408196260f6c5804077893a013c01380ff013a022c00f8423082e2bac0ec82591aca0b7c03b837b06ee0cd41c383371526123c1418ad915fa02041334077893a013c575802701fe007c045809d05be09646b2806b093e15a42588077093a2bac027802701fe022c211841703b209646b2822f08d61f440be8259082e107c1e48ceb1a960efc48682011ab511ae68c8aab15ae0eda117c49d009e2bac01380ff003e022c04e82df04b235941178a8708d50b7e04282de893b09646b28005157a0efc0028d6b027e2aea000cab100022a721fecafb15662a7c000c1cd01c20002117c22f058e013c01380ff013a022c575806b0936127424f85790af615a4243846d096213641fe84a300ef2a9c54a80770975128e027802701fe02740458aeb028a00340158a8f039a33ba1fec04f004e03fc04e8aeb152e0ff45544267809e009c07f809d01162bac002806505960f6c133448f8c46195c103862e8917001425242df82f60b7a235c417083e09641e48b0d091e122a16fc2bd000a019416f806b093e15a425883db15f62acc1b78a9e85bf0af4133caf1155207340358d330e3501e60428079004e03fc00f817b013a022c5758423082e076416f82db000a0194133848f077e11aa1b7c1cd0d0d099e12c8417083e0f2415e808500f2099c57d836f1566128c54f42df84b201e401380ff00420b8415782de894705140e680e114a622aa247c3bf15e1122e5788aa908ba07344554409800a2af41df825905c20af416f806b093e15a4291856687fb00ac1dec0e100890dbe002802715922c2469c80fe84cf14942e1412d879e0bda002c057000903ce1de80f2800b0014133802708a6108c20b844f05a216e416782cb091e35cc11385111986156c0ec8b1d0053086c079400580ae0014457826700d6126c24e849f0af215ec2b484e90a5e1364014812d06de2c7c58d8af519862c746a0848b076a08b41458b1886df099c0028169108e07a44798d7108d6099c0f488f7098e3502096c029000a01ac250855d0a8a126c2bc8487115e099c013812d163e2c6c55f8af51606010c270807106de0a2c58c802f009209f413c82f506220c8c1be836b16410dbe02883b51ad60a4c09e817902fa352c1ff82f6825b00a4002806b0946151c2af84a10aba15141338027025a2be45788acf15fa010c16a8aff09c20a7c22e836d00e20c441be83fc825b00a4035849b0af213a4457826708120144096836f00fa02141da8acd098e28cc1f38a371a960f5c0be8275004605e2263c3f107da2b7c4794409805222bc1338453089e291c14e8aa3098e1174113850f15a10dbe028806b093615e42748d5b1ad6072409e83bd02f205f40cb412d80a204b4457402980d6127c2b484d904b2)))) (q (q (ReplayFast.packedGroup 6 0x2d1c1c38b4f0582073c1318d6b168e04fc5a241478292051c20a41cf968e01045a081cb8bc600261df8cf71aa609b4004823304620edc0e781cb1537111c20a856a87070cec24a8b50813309f403f806d06fa016c1c1809905ea2d3a04cc37d0706016c04c804306fa09f45328bb283e7005c007846308b607cc0fb80c08133016c1c1809904fa29945c54497889a168a1e0c30d171d026613e807f00da0e0c17a809884c3113414484970ae9026602d830d01da2eb41158039012f01045b28b93027e098468d8ae51ad6108c67a83c10776025c04c8161082a29ac2b584470b4509865c9804116ca01ec00b826102c6135c211809504222dba1c1c05b04fa01041c1830d15362a841408aa314ca321c62b813f01c634d42438d151a4a09840b14aa3861a29946394aa180fe01ec0218a6506ee327a54ec043008212d45ee8c4d00d6312a54dc27d00b62a6c140804314ca320254dc38304fa0c3402d8a6518fd2a1e1e782f8838313d40e0438380b609f403f806d00860e0c17a8c268707016c13e801b001e0a045328c230706095a2a8cc19027e0104607859f1a6a121c68a84ff877e058a1c1cc19074e3054016813f070605f40ae84a508d613b42448c1d032e011409a8c0e870701b40078d2b179e0e0c0c28c1c87070d542d7437384fa2992030c11500c1016e54380430082016c5508c5c80b715445438a9d00fe01ec021805b06e630a211dc06d09fd016e1728a8707062a6c06e806d0086003c015808d154231e402d8bf504760b4a02dc10d00b52a862a88494953f2a7c630810917d12a7e086810317c52a760768a9a881b104c206831a95371544537c27d067d15461c18285150e010c0208a6f0aa20c3454ccc5501c631c22a8ca6f07062a1c0208a9701ca038c2a84a978086010461b80e1181929be1998a6e952b0c441bc438380862a1c1c18b7a95270f641da8d6d170d2a4600d800f07be095a543c28305c62a1a0ccc19905492a3e1018cda950f01fc03e807b00320ddc5ca83bf1a5a05ec5ce4a83802e01ec1084a7f80fe006c1b84a7d80fa01ec53dc223042929e60e281f7016e079a53bc07f00f60ddc1fe4a7589ea06f2539c3910751211e423844c892b01fc03d837880b7016c24a80ae94e30de45c04a6f85ca1652536c04314da0a0c1428c2094db010c5a6827f169529ae0628d0c94d30f8c22d4a6796ca037c5a74a6580fe01b417a4a6389b20be2529c0e101c63042523c04116ce2e0406f8b50945312842c4459f81c603945ff4501893614022c9c59f0b26098c2cb496b846e0dc24a8c0950199245609a85318a621132486c56d0a9e0ea2478c305088a10aa45ec465197d22be1c983a88fa3092c1d4450d88b2046c28681188ba706c405a81c68aa7081410f4069807a01a224ec49d0aa516ae026805107c6063a2d4c7d10ba616ac1a885a8908f15b427a81ee8ba70d641a985d2896f068c05681be809f0134027811c887f10fc25b42a1872605ac15083dc8fa307dc343440f87260eaa205c40b081d1c6e219871a8817102c604810917cd15262a48584881f103c62f44838906074a38dc1d30d7f112c241c4830aed1a960fb811a897710cc0d481bf0976074a343c04d009e046a2fcc10d02062f92207cc03021a2f82205c103020a2f1a0a6c40b081e0c6a0a5c14b029a10aa2e1c3f903fa345a2dcc13f055d143e11a850e8b6f02541354581859235222bfc12301f115f604a8d1b19ee0edc211883f04ca059a2bdc57f0ad515e61c98cb28ae332c422443af87260eba2b4c5311955159e1c883991145159668080ca8ac701440c980868abf023404a8bbc8147028c108455d84fa0bd22adc423091115661d08443085515560a0817f02e1152e16c854a8aa330041918bfc8a9b081c66f454b847a09d224ec49d0379151e222832c8a8b118422d453f834608140e941f383e6116a194c509065207ba29ec193042514ee2b6844a8a670e7c1ce80248a63145410f452f817a071a296c1a503e114ae1c983dc8a47064c2fc4521846a0a3413940c9839a032225fc17f028212fa28fc03d1a55147614d82f88483090411f842a8a2704fc69a8cfd02c1144616e818c8a1f0a3c13a450d807634aa27fc00f1a2d132e0a28cf7107e132a27cc83f0a99128e06b802104e51256251849489d7148409c44e5834a07aa270c2d504e5137e16a82f489b3101c202845a844b089422d44d58046095a268cd491a15133e19280da899705840e4820c898f040405742ab80560aaa0c5c127013603520c3c18b08b2061a25fc4eb02e108ee0808d16847308ec11c842a897713ec27944b9864e0a5413c44b1864e09ca256cd5104d112162198484853f0b4414f437580020dd2255c5710a7512a62b884fe894f15f4299444f8ad2113a252c56909a1128e2b484a8855f15e415744a18a3e147224fc51f0a19127628f84f88937152c29e44978a9614b2247c5630ab1122e2b1855488ef158c29544758ac6154220ac581082911ce2a3855e88e315742a2446d8aba132a211c57b084511ae2bd84ce882b159420a435b8a7e0d6a006c477001911a623a800c889f11c4006442388da0032157c469001901a6026806880a7014c157417b80a205ea0bac05102e905e6028817884eb010c13a40d58082035206dc04101b50186026806081b3010406c40d78082) (ReplayFast.packedGroup 6 0x5341708285025a000408b809706ba09f403e807b008601046138c5b01da11ec19f830b08320cb41d98441088a0f640f9821518ee3264275c1cd096911ee020804318b601f403d8c77071a038c25a8465150a072410a8c9886cb13ac022414d85c20a14096827d06ca010c0a68c2686cb03b41708285025a025c13e807f00da051c22a835d0086010462d8c77071a038c19f859b062229dc1b285a485c304b408b809700863084170847b18e2010c64d8c2101da010462a835d01c60e3423085a10802323a23dc043193603b40208c5504660e04071859a85c3045c09680430082315463880e305c23084076828707bf11dc2d181cb8ae61132096c2830502045c04b827d00fe01b402081cb0ba20f7c2cb8593062e04b462b43df84fa025c08b8281050611ec2e882cd000201fc03680410bbe315c62182f707be13640e283bf1aba079a2efc1cb0502025c1668117062e038c2f1800918cd174604b8117050203b423dc04117f60c5c23d41cb8502045c04b831108f603b40e5447b859a01045fd8a931815072e04b831105060a04166811704fa01040e58c57190e31cc07180090b45072e03f806d065e0bd208bc27d0036003c1868257012e045c166807f00da010423d85d105060f4c17b8bff18320c5c0e545d184fa11ec1868117012e01045a083170bbe174413e807f00da0bdc2f082e7169d11ee007827d0036095c1868309022e025c1ae807f00da010c020832f065a0bd422083d315322d3c5a4847b080217ca54cc2cd0506306460a813f12c511ee1df8b4685db11ec1764117812e010c08b830d184e010c5a6804117fa0b0c6098d25181913e60b58ca48833010c020842508320cb208bc27d06e60c34021836f0b220e2c22d837d00f601b40208017001e2d345fe8c0d01c6170c19d811701f2010c5a6804117fa038c60b807d003204040fe81f703f604e40ba81e7099213e460d4a9381c629da543c2cd062e29de6a4826b090e34122efcb4700862d3400d800f04ae0f2c1df85de949f005c00781f903fa03022c8c07f00da2a4417b458f839a33e22bdc57b199d162e07c8b6c87f301b400785c307f20c561f0845a80c301b40078060829301f400c817d02ea052459b817f16710be62198a4f198d05260c08185170502660c18b96812f025c0a4827d01320be41c380ed07fa01fc036831505ee0f7e20281f2862b2e540768043176a0ff403f806d05ee13640e281e7059e14d217cc09902920c5417c8bb904fe0c345d743c180fa005c0078019038a030418681fd02ea2e62088caa1028a010400b800f01820c3422d8b61022229e45b581c90af90be617c8096862b02640218097176a0be603f807b04270cbc1bd41cf84262e9a04cc097029209f4021804101320a14140832f0676073c6458c5b18ee038c2d185970862111c2b58caf0b4a2a1422f41cf8002010c02083870716317463c80e30b46165c21884470ada15ac27a84f7081a053422d81c5037e163a0a6c07f00da051e20282f68133025c19d8149012e073c1c3838901320004197830d0b2e168c218814708b607142c78cd90b21051e2d18431008601040a68c9b18ae321c131825f028d05362188283088e15b42b5854f09ee05341d4859d00fa01b4007801907be0f8c2ca85a11a5616340ba82e717e632340c18c7e846731c41418c72839f010c0e7830d1939073e04c8041065e0cec18685970b4631642c58c88828f0c540a34099861a010c020809905062a6204cc3c1070e31640718c74812f052404c8a770bde073c04b85eb085e111c2b6854f04660a0c140827d00820c34076859b05f20f0662b80e318e50be603f806d002e003c17c84d907a607142f485bb01820e4455283ac846702642f780970bd610bc223856d09ea073c53b814904fa01fc036823304fe0efc5c982f909b207142dd81ef0b8108ce2f583bf0781025e0a4830d013205240e7823304fa025c1e08a87175a0b041e783cd15252a860e2845a950f01fc0368a86812f05240768099039e08cc1e783cd00fe01b413e82f9045609fc2f4824d012e2e2a119c30d05020a0c13e807f00da01041e782f918ae03b42cd80e31545073e5508149039e02640768aa70bd20f4c2cd827d00fe01b417c8aa9046617b2553c59b04fa01fc036804300822a9c17c8aa9050a2a62554c0430082316c0718c76954f17bc1e785eb085e0e44223856d0a9e1f442ea4aa582aa16ce0fe85b29543073c04c80431756294c2f4824b0ba9294e021827d00fe01b41e982f90bda2ecc119c2e70ba9073e1868149813209f4021801b001e05240e78c2714da08cc2a8c5d504ae0b9c1e985ec846705240218b4d039e309c0208bfd181a038c536827d0036003c12b833b0b2a0b9c1e985a0839f010c0a48c29070e08ca08bc043180a303408b81cf179508ce04c814905c209f403f806d05f20f3c2f585ef085e111c2b9856b08ee13dc1438245061e0bf41828cd30bb905260a4827d046629941418551182908ce13e814905020a0c020832f04660e1c607859f067630640208bff0b2e168c2c5c263062a0c6412f8147888e15ac0a38d6a8707136417b4233865e01046158c01184a294c118c07f00da006c00782f704ae0f2c19d8592839f04142c5414981320524188832f168e01045a085ef06e62d3c160800882932d4413e8383067e)) (q (ReplayFast.packedGroup 6 0xccc00c8001022e29fc01a82c101ba023400b807b045e016a03dc117003201fc03d85dd062e29c200bc0010032045c00b8a7f006a09f400d800f0222177413185eb00fa0b9c12b83cb0bd901f600c8001022e29fc01a81110ba900d613e8175176e0b1c06e808d04d60c4418b8bb90676125200bc2b9002d00ce036800f0b85005e00c811700d60374000808d0066005c08880cb0275005e01a806b01ba023403d801700fa03244b284c9026e040408180f916dd01f603580dd17520234065820d026d00ce08b8019006601ac06e800100f6005c03e827f02220b4c09c8101020603e45b542d3811a032a03ec06b043601f45d4420d802e0404081857f16dd01f610c807d00f6077c10640cb899213144b280ca806b00d45c74117822e0ae613e81758676299208bc019000200ac06e833b055605d4022802b011a045a158c08d0b6a121c23c8d270966097c67b4175811a05d4141807f00f62fb469a84871a4e08542598a9517ed05d60158045021a05d2155c283005602346358c65027e34d424382a39a2a16e412e816282ef0d5c0bb423b865e0cec2cb41cf8b2201fc036800f05ea0bdc2e185448197073c0654215862e032a0e7c25f1a9105de15184ae822f122467d8116829b0d1407a411780da003c2638d1680b3061402c4115832a0882060c06d001e34aa00cc0010086045c00c807b002e053408081150002006408b80c1029b010c0208c37011a02a454b82d2822f045c0a68019000203940158043008205dc62d808d056105de00c800101ca00ac1b2811186fa04420bac08d01ca0aaa0a6c001021a0404021806d0082003c0a68d1717b905360808001021a010c036800f029a345c5f7414d8002040400b8019029a0434072804304762a142bf8bf0829b0404021806d001e345c54f4149886214e418d412d822216b2089c07b002e044c07c411784fa01fc03682f500320004072802b022e11bc264411786fa006400080e500f6010c00b81390202030408ac0f9153d03b61c5845a8183040411d40198086000400c8b7b01da0df4021804116c6023406f80cb12ca1324036800f018103b6021804116c6000400c8b7b011a037c0658965099209f45328bb3022204e408080ec82230e0402d40ed808601045b1808d01be032c4b284c900f6005c13582e3022204e200cc043000201045b1801901be2dea00cc117008600640768389176a16941b3859881db0004021801906fa2dec0768bb3022a0dbc13e845b0b2a0b9c2d08a9114fe2eac1598bb0822f0cec00c4115808601045b1808d172201f403d8115027213244b281770192072453d8ba6822b01ec021801702020446081858a81db09f403f806d05ee0004021804116c600645bd837d17220dbc07681c9039a2e9c53e84d881db010c0208b6300da003c06f817712ca1324060c1390202043468b8b3e812f1094187401986e6010c5d9801916f6025c1c08043172201045b1807d00f6077c0f282150b7a07345d3409780860c4403f807b06f22ed200cc31114dd000613e807f00da006417a800080130c141874001822e00040a48019012e0d7413e8043008203b419f830b00d60cb4220800917562ecc16883810bd617c452983ed0bd2092c1764009822e00040a480ed04fa025c1ae80430082006419f830b065a11040358311059a07cc004827f07022e3c1df85ea80132e4c1df80090be901ae021806196f22dfc13f8b7a806b09fc5c94033973e09fc5d14019829a000408b809704fa01f4021801900662eac5a680ed00c22cfc01a8111038a293c060810114f22e840ba81c900d62e6a088c04300c20dbc1ae812d00862cfc5d5838d1766115423284610572175c2e28191174206542d7406181da010c0208b6306de0d7403e807b00c204441c68bb308ca0b0c5c4813f0b1e073a088c38b0222116a030ca4f00c1044622a807f00da0fe417b4033812e0d7408b8001022a11541c68111029a00cc13e812c822b025c088811700020534019845b071607cc18b811483e701045b0827f16c90456197814d022a178a0a4ca6d169d045604b82cd001104461ae807f00f6010c020801b002e108420b82df06e20844196831706ea176a04cc27d00fe01b402082df16c209fc1c18b64806701f4020801900662d845a080ed038a03045278101022a29e45ab81751666072401c8b5d00d62d6a019c31706ba115c1c682cd00da003c2e1803300fa00645a48b85167603b452781f302ea0262019c45308ae11640a482e116962cf45c380ed078200cc08842e180f6005c11581f303fa07e406080f9168a2d0c09f80390afa29ac2db41f3865e16c20a6c001022e025c13e804300822e445ac8b47171e0c5c076827f17260534527832f00c216c40a48b8c829b0d24096c07f00da0e0a000c27d00fe01b40218041000204b41708285029a305c6228c8b18d2038c1c180ed0086293c030858d18f62fbc0c28c82829b0b84017812d029a07cc20c838b096a11ea060c017001e0cec06044b58716000403e807b008601042ae8bfd08b6038c25a822309d6307a25ac4b5150a07241068c1e8abb000403e8017001e0064076845b038a293c0608061020229e40ba81c9153911ee000807d0086005c0078019181a03b422d81c5149e0304030810114f22fa46378175039201ac636441980fe07cc036855c83e7) (q (ReplayFast.packedGroup 6 0x22428f44958cde0d44332449394620d444f9431d86ce0c720e5c1550183030420881ca8913081410e431d85fe0c7223ec07306f511ae1ae8098855b0d3c235410d855a0432018c3a10061072e0e583aa8127024c1b142d385a60c3a1d7c49d075d11d61a889e4839711d40e5422d886608b223dc06308e20daa237c0ef023111ae1aa879488a706546538453043911661aa897287cb0f9422d445388fe146a08ec03d023910d621a89828897050422784e302dd10f60d1843303a110ee2168433085e22aa1cfc39f07650b6e16d896a86330c641aa834f102110661aa8938821b330c6b8810d06590bae1758ca687f30d541a7887687bf065410e43cb86a228621e0c2fd0826334418743978f4e0d443cb438b91220d4443c438982aa10b46678cb30ada104453a4385870a0d541a789ce870b285c1a889da845f08bc394437987020de21c1c35512ed0e061ab822e86f3276c1ac872886ef0d541a789ca86e720b41a8881c86cb0d941a8834f13bd0d9650d835513a50c66409835110490bee17d834f062b0d544ea42fb93c20d4450e42ed85da24bc1a8894885db0d3c1aa892c85c7275c1a88a1285c3091418742d3848a08c2160c33b0ccd0afe0d381be8573110421542b3848a02a418742af855e0ac638483550e590abe1ac835713bd0aae1028cab022215ac1bf82a5995e3332144c28906aa0d5c38042a3854624bc1ac86da85470d541ab86d68513275c1ac872484c309844f083590e5d09861aa83570e15097651f835513cd090e121881306b21a7a121c35506ae1a6a11dc47d089108c62b888ae845f0d3c38e416182c2014a116c1a3153508361c8842f196508260d1843d082907ce0aa815b82b632aa0bac1750ff5073e694874a838305540cbc1a3037905de1688d4a82eb0fc43f94161848608dc1d9415b834633520a3c1f5032104e607886ee814b029422541378266181a096c12f0221045e1008568822704cc088c2050ad1043604180d481f30e642178a9a81db332427240cb8406333c66284e4819333b40f7409381261612060ccd5089902c61f483f1135502960e0856c813311841c64033806626ba049c56f199d024620981be811b10e42a6401b857e006a03fc205199901f6092801880f707e42d5406d85ba0c8c290406b99fe011a02dc12b06ed016621d8431086e296201ac033135a0f9c4d9403387da0fa44d4403187460092015c23509c1006e11682b3054900660528210802f07f4007c461062900262178391121a1122000c04100120064018800116aa010413e807f00da0a0c17a8c38800300c40048019000200d413e80e5050600ac020807f00da006c00782f5002e311c12b83a71882313c09f8d350912124c235803302ba08245ef40358012010401a80310032016400b8b65022209f400d800f0aa1016602082df04fa01fc0368a62806b00c402080090032000413e807f00da00d45aa805905ea2d9202cc009008200040888b5716ba0164599811301822d4c0fe81030b5901660888001021a06142d9812c806b0104054802b05060dcc6208c390b3e34d424384890926313c68a8041188e04fc0b1825d00662f7c0898c2d011e16e2019c10d00b100c60048019000209f401a803100660e2c02082df00fe01b40a3845a80670a04015838700820b7c13e8033186a30c461d81cf059a2f4c6198d1b1a92124c2358487008a30bc09f818500b202b40ad4033850209f4072803300da010400785c300fa2f6a019c0e500560df40868364806300d4020800905be006402d80ed00662ccc0208009006a00641c38b67059a2d540008031021a01045ae8d1b092601645ab405b84fa11642c88098806b0104004803516ca00645ac8b57027e0b04020896316b100d600c80090082000405482831872167c19d85a30012010400c8283188e000401585b5090e3454620813f0a26058c219825d0776111c157856d0126024424c4017808207cc140828318ad002600c8043006a016c14080090466006402d800101c20ac2004c017000200d4054827d00d6002419f406b8002016c0708019050200d41c382b1150e31d202dc0010032005c01a805b01be01ec197806b00fe006c1c38b81062e176c5418b69069a0dc45be407b84fa01ea02dc035002e000413e805b00f70cfc054800880b7005c01a8019000202a413e8043065e164c187841b084a0f2201ac0170002091401a805b01be168c13080170002016c06f808d04fa00ac058807b067d02c602d80010056005c06f85a3048a023400c827d065e08ec2c9825b0632111c2b6854f008a0f34243859d055e0e5c1d4407b8622159202dc0170002006401a805b048a01ec1ef828880f7000400c803500b609f401582ab00f601f6197823080f7000400c8017006a016c03d82fb092d01ee046859b070a05dc10a405b84fa0234054807f00da03845bf859105ea2dcc19a80ed070e291c1668317076e072453e81cd16ed00d613e80170032000400d800f006a037c088859b04ae0cbc2ca859305ce0f2c2d0403580320a0c13e80170002023401a8b3516ea2dcc036801b001e095c6958d17074e05f40808b71006e04fc0ae84cd09a6129468a800509da05840588197039206e410c81e6806b0064000808d006209f400d800f04ae0e9c1418b7316e22dd409f818502ba0a8c26640178676) (ReplayFast.packedGroup 6 0xb3c1658bd117962f34053823c82530ed4090c09f177a2f0400f817b178605140f4812102e60f6c5e68d2d024f008415e83708243295c2048d1a80db0a4c270402b858a33da003cb31025200ac5e7812717962f0404182851792143c290806d076a0c441938bd117760b4409080070b6e2f1c0918bbc825300ac5e7812905862f441648b3082532cc409482a9178104a659883b5024e2f2c041813b04ea08d40948bc88277049c14a8bca825300bc26e4127978200ac5e7806b8baa2cc2015cb3102522f1c0938123025612c45df8bbb0abe2f44035813b17960b4410a8cbd09660c440158bc9005e339210ac129178e04ac5e882d100c504ee0948bc702562f440938bbb09622a1a035c27d052e0a4c5e48bcb005e01ac10a4129978a04841348bbb177e04a45e8808300de086c115813b06fa14741ff8d030b9e13a2115c12104d22eec0948bd1178213142368d49008a0b341da822b1795038e0718bbe84d309a45e044b1824e0c1e5df80e317750b265e0812902562eec5e3826989d62efa115c2c9179a0a442a54121977e2f0404180dd0812038c5dd84b91796049c5e3812100c611c467b883f1aa604a45e8845d096216d4188830704fa0a6411582688b6b16d4136430797a22ef4041833f06fa0db41a68bcd06e208dc18344b9852a0c9c290823f04e512c61da83bf09722f2a204c2cf05a20b141658bcb17a22f3c5e68291081109be16283b5010a0c4413784b11776001c5e0416799862f32003c1cd19ee0edc41f800702cd12c613884b0870f0a0c1c38bce845708ac5e4419b82fe066a2eac2830121133e07584ce86530ca407245d186a6272a2cac73706a62892255c3e10955144e453895f04022412276c4ed10ae081c45f44ed840a080c42444d389a61d3c3af82070f05134e2ca875d04021dca0c1c51309d906060c0818302fe2f620c0cbd5030230fa11fc23f061d001600284d28b9f0b446a445c78f9a1d5c0aa88968b0b08142c245c593420d544be45c3900607bc4664435886e10d22e0c86106b21aa215cc3050571154e6558cc5194901fe0fd80bd009d00762a9807e8023007400882568b7b10c411845bb8b7623b41ab86c48b770d4c1a786c68b730d541ac86c6895707e40c44411886e031c102821d095614620dec41103790a6e14d872e8b6b002c0b145b3994a05a40c445b1872616c42244409864610222d8c56d0ad6135611882450081005600a84d48b5b081c0d481ea8b370b5413c44ab895212ac0e9841388260c7a2a9ca290aa51236167848c8ab70d443494549812a03d221cc06f01060bda009c013087107b60d481ec8a8706840f644bd8252036a21cc02104ad0eee35783510d550eb637c86ed06c21baa11ec2d9047a06321b5c00b1ad509ee1f0827a8137026c06c433d86d603d4688854285370a6c39283d30e560fb41e6872685370a6c39583e90e510a6e14d856d0a9e0f5c1e786ed0e4e0e443e886fe8537333c396426588721524666414381de0392048c2cf10a900b60168091005a050c1a7800107a217320a1c34f0bca0fc42f340e9834616aa072c1a503d902461aa85d8805b00042e7802d06621772016c02d01ca17aa016c02d0b7a17bc21880010b9e0f542f481db012216ea052c1a5082902462f784490ada153c1c883a9048a15ac2e0804189ea06941e08414805b00b4063859b00020cf42e7402d8002173c19e8091005a06a42e0402d81ca17ac0208265014a0eec048815f0b3617bc21884470aea12042b6854f0002173c24c82fd060603a400085cf005a156c01783ad07aa17a2016c02d0b7212f2074c0e90152050a072c00107a2173a048c0010b9e02441e885ea808300042e7804300820a6c1eb8c4d18b610042f640918b7a166c2f78431088e15ac27b856d09ea010c02081db0b7616b45b18c37063e039404845ad877e029605285ef0862077c0f185bd0b6216ea0a1c299061d029602083110bde166c19f827d16b210c405280e518610296020859b008631145ac8bf9061a310c115802f014a16ec0f080bd0b8e16b40978c30814b01045ac85ef014a335c0a181a70ab7156c02445b183461afc0ea442b835208040e8430b88560c2c0e3409787c6025c1d944db829605ea256c465071912361df84ad09fd011e142802f008d011626d848d1ac601122d7c1a50b5702b466b45a586b221fa2d1c361199916360fb811e8acb09542b244ed8b1a25b202cc05909d9168648480288b3b05fc10e4307860e0c3a2ccc59911da0d4446d4599869e0d5446c45978eea0d543bc4595840a080c3a64593840607b22c8c121013e03522c7c19302f511f6037847c8697141c24c834b03d915c62b887c48a7f10e429f458d922e080445b458b8406087a2b7cba319220a046494483885a120c667455d888615bc21545138a2615722c2c203108515fe10089128afb08d40d7457194be05ac48b41af835e06c4012456583f609442b2456f836606d40124565817a15422aec8c3040e21722a8c5d3038e06bc012417582ea1fd22a6c91107e2242a2a3c2ff06ce334a29cc2e71941146e10181ea8a270814101884e81a7034c2a3405d80ba046a276c42f1419138e48c8851018e18fa266c8590c8a031c4a044c992ee0d444c844c787261f4225ac9f906a228da252c42d086622d224ec3511035125e1a888288113))))) (q (q (q (ReplayFast.packedGroup 6 0x25d2148c281190d0a2e14581c6851b02f4146428f850231da016c0ef046d00060168000851b0114145c429061d000600085cb06a2173208ec2010b3a3292016c3390059042601f811c820b0d64364410386aa231a001c0030212041460740038006040c5f5423d8daa03c448d418188620602115c35506b20a6a071c23d0e0e0d5c4ee406780ce08ac36940db81c6036a13ec429008909b61a88720813f027c1e4423f84da0cbc11f42758402141411b42738402332a136c27504e6211c13642798b0a235a13ac32f03fa07e41214273865e07e40fe8243066609cc13a81fd069e0d5437e427786aa1c0a13ac35704e70cbc0fe82730cd60d4c300427383fa0cbc056829a84df1b04056862e84db07f419785ba84d701340c3426984d21b641a886d684d30d4c1ac892c80cf019c115c22b0dca081c35342418b721b0a11fc1fd055d08f61aa83590e5508de10081ec8457080c10086bc826704cc2c5421b826a04bc363421595a62bb4666413182622554394812f0ce507a6081858a839b080c2bd41bd89da144a0cfc20301c9064e17f8367063506361038362830b0e4c26a4181886610b4447417b826a04ea0b9c3e1032105c621b831c80b310b402c4167846a08fa0b2c03d046e095a09bc0bb016600c2098c137026204d43704137826e191209dc58b0a2a333a094c3e1196d049e1008120824b031c0314121835210fa08dc0a908dd03fe24b881881ef0e443e840eb825e32b428a858a81cf10bc004824519ba15b4020856a81c7038c52a83f114b5038e1f483ed14a1036e52c8a6107ce297a02ac05503022f5a06bc1a9093103562bd837f0a61033e0aa854f09ea06f41d540cd8406333c2bd857706fe12842c540a784060d8a050c463000d010e021857c80ab01540c08c3d030a312204fc24104e5024646681351171022e1008207125100ee08d803b0231021e299804680eb07e42a84073840204bc2b4406d825e14c2035c1fd0231018e22680e7090215d2025c67506aa1992024c1250421011e1f183b2808b07ec297402f8b5a2b4c0b880ff01e9007e10381a9018e120a005c16b0b59001e0fb8226800710245e08b31000e2eec0718007177600bc0398b311a9233dc6728a77090e20fc00183110096058c13e8263076a09e45e54007800e01145e080070622002c1928bd080170b3400f40078016001c0364045864e2f2a017c045179e10245988047179200bc14284dc808f10240238bcb046a33dc0248bc300a201145e780471796010c003806300d609d42b1808704e609bc5e3406b978a011c5e582d9179a0b745e8858109d201145e78401033e08640248bc3000e01ac29e8bc680d72f140238bcb05b22f3416e8bd10b0213a40228bcf0802340c5df4049808a2f3c204804717962f145e08b31000e05146968ae519ee0ed4273847308f201245e4823500c6152c13a8bcd010a0f6c200807502e60fec10c820309962f1a031cb31008a2f3c23c80491792011c1468bca809300bc1428048808b011c5e582d50812010c5e0800700d634b4022806280d72cc42048047179601ac1da828b0b362f240178327060e3392022c40917822cc400580071ad6356c00181c9039a33940228bba80d7011c1488bca808f002c003806b008e0c44036c0eb01ad011e03682cd008e2f42036c01f1781011e0238bcf05ae2cc4036827d070e0bd2036cbc101222cc2035cbc11776011c5e78007059e007c188831715162f42023c06b1781011606e80d4803f0efc292813a801701145e582cf17820efc00f8bbb15ca0ee467a8527008e13fc598800b000609b40638ce4808f01145e582cf151a2f02022cbc10812011c1da801f177601140e68bc700da01140e48007042d01b60c98d2d1785018e5e385631785011e0108047052a09d2023c01f1776022c15e804704d6038c598404785aa2f3c00f8bbb057a3524243804500420c440638277051a2f240238b30808b007c5dd808b0042011415e83b70622018c14a827680c7011415e8ae519ea0ed40b28bc0808b2cc4010829504e60c4413a801f1776022c0668cbd01c60ed40228bc0803f2f040318bd105a22cc467b8d5315ca33d4003801f17960efc27f8d5b0016000c0e4826d19ca0c4406e80da803f33dc23c801f010a001c036809f04fa0c9c251409f855213741da802f0a1e2f22036c02101ba033c025827d04e5018e0108063058a0b3c5e78bcb065601b2031cb31003e0214010800700c62f2c1df8d5b0392133a031c32b031a09cc1da827d0551007e00f8bcd024e018c04f8bcb003e2f341da83270479018e5e0800700c6357c5e3409f800e018c5e38bc1077e0b3c6af401f800e018c5e3801f01a2085a00fc09f17960b2c003801f00c62f1c5e08021031a0ed46af409f97820efc0038063178e2f041638d5e803f2f0400f8bc3028a0af40318bc7013e2ef4061808b000e02845e582dd05b22f445e6834d07b62b9407b84cb19ea33bc0f08829097628c2050cbc1003e2f0c15e8a80803f007c0bd4063978204a4050806319ee11c46a980a7062204845e583bf02770dac13641218622027c5de832b17a20a7c1a68166814f027c5de8bc101420ee404e8021014e2f4409083bf179608f413b806d179a0a3c5e7834d00362f22053c0a1004214445e580a701d612f2053c53517810286050809f05a2) (ReplayFast.packedGroup 6 0x117a0f9c223044907060fd8544828b05140e041ed86a228b20f5c35511b907060e08726839b052c0c441c186b227620a2c35704ed050e182832c807700ec69586a48277207c1aa8834816b02fc05a40c5818a254a09cc367151d04de1a9866c816b02d401241338e320d4438041138dba042e1a9894a81db0d444f340df81660092062c355126102de4bb83590de5024e1c1899c805f007c1a6801f05b200740178463003e21c446a89b9040e26940f0880b13620efc0458791038205ac076408b87c2015c65b401d803a007e049808b016e0314667856d0a0e037c089820703da03c40f2864d003e25fc19783570215044e1b180df8d8202341d6833b0bfa007c19786e8818b02dc04580930df2037c37c84330676195c29d84f5096e078440640b781261702045c0930116170423680b70189042e078898c818b333c2bd80c50ada15dc28384a103da0eb4078891b0266263205bc5c10116333c2b68507016e07b411e8ccf0ada141c0f68111039a04bc078833b0c9902de19d80b681bf0d5c4d040c591721b0408988cc816f22e4360812d0c5d024e049802f016e1714667856b195e0c1c0818207026e042c2d180c5040e333c2b68507100207cc27280df0f0d03161038ccf0ad632bc2d1856d085a26441c980c501ad042e667842d0ada26741c980d7018a04e440140c585fa02f416940b78126042c09d80b7199e15ac27d856d08660cec1be81010af60b4419781450352074c0a181e1018a194c325861b07260c4c11640c58352141c219801f018a26143ff839301ca0d2c19e41438c9e007c4c0413b8676235c1df81ff03ee195c0f0880d087206a4063843f097613f405481428217024c43983bf03fe15ec197886306ce219206fc16904f502de0ff83be8127022c04980b7028a07ac06f891d011a0d8448d40df83520404655813b02161c6c2b680df02f613d428385c30b2607ec05e846e83d7024c0a2808b016e0cec0f5863f003e0cbc48c41eb820207361be81a919560234085871b0ada0b4400f80c50a0e164c197896f06a20cf20a2c8c706a2232a05bc8d7134e24a40a289a11956045c2b681350a0e195c0f680b701de046403581fb0f2607cc406414591ae0cec32b81a90e36031c21c413989ea141c0e085ad0f1205a41f081fd0311042e0d48cab011a04ec38d856d05a2141c68485928127022c439884310a2042c433817b0126188c199886282170cbc0e6402f805e21c44dc899511aa06a4103834f133e0cbc19d89890caa031c1b38264803b23544dc8995003a0d3c19d899e803b249c438865502162624197899f026a0d8400e410b840e05c42808120805f051414b81eb027209bc0d4829f040e09e42b6850703da116410382790ada141c0f684f5035200bc1a9810b037e200214fc4330df2203466b8357015a268419d865684df07ac43987c70d5203241bf80ad0676188a09cc9a710d220141038139090907ae42187db0866068c66b8371067609ba0a2c101052e07ac14f83b707720fdc18d802f840e06a421982790ada15ac28384fb0b5a2b4c0e981d1012a051401743f7877209e42b584fb12fa0d544d0833b077e0cbc32b81ff0242262a1dcc86f10e60fa443643b783ee269c4348805040e121408d80c8853f234c1dc88d683d7040414b808b053e09e42b6856b09ea141c27d83b7081210cc0d481ed03d6074c0e880ef012a051421e857b05a200bc40489250ad20fdc684402f8af607b41f4834510020e24017443d8866203466b81cb015201ac3c9440984f215b428388730f8e0e2406480e50ea202a41fdc0ef00d50ede13c856b09f6022c46988430fb6235c060843d07da0fbc6b6429787f60f6c1db8409052e081c236c6f906b225f214bc1e508da10cc223857b0ada141c0f68345052e1baa236c6f90cae09e41ab856b134213ec0908439865e262a204c08b07f610cc1ed83b7088e15b428381ed081210e422cc6f501e2264a21cc3ed0721102628381ed0df224a4083856887f717041edc1e107b60edc05e81fb011610cc223856d0a0e11bc0f643db876e07840458873199e15b428380bd03f60464077854300890ede0f088d71086022c1db88ca877f119400343b987d223421dbcccf0ad632bc2bd85a306ce233419788c8876733cc21e4391840e06a42168cab0ada15ac046850709f60b442d68d2d03a104e609c898e84f31124667843310e5022e13c885104f2022c45c41cd90e621c4428884310ca218c1b381cc84f309e4100858510e50e1e14b838681cf0e4407343ab824e32943c2816b13090e1e37583510dcd0dfe354835710cd0dc6360835711990dae0fc828a86c70d64463434d8dee0d4c4ca432b9a0e001a18ec97b06a2265218dc99306a225e218bc245078208b214dc29b12e50c1e433835510c1040e08188cc85eb042412b42938526266a16cc97b06aa267a16bc80306aa1ff214fc8cf134a268c48f8869053e2012164c5910231027e2128429013d04de22c89988003000409b4075800201d2043c001010d00c60008030858f00042ae41af800206ba162c0010ac90b0e0008550804b000401242a988720e3203bc1a9046e080438d821f012a041c07a807706b5050e283814302310a7e1008433034a335c242823b015203bc0ca806b0f150a6e1a8898e852f0d641a98970852b110419f429386aa)) (q (ReplayFast.packedGroup 6 0x153c10580f7017d082e1be86fb04c6031c190831f07e20fcc1a0836d0a820d6a0ccc54f0de21cc4263870282ff05fc29582cb0331064e1f384470ada141c2364137842e0ee4223856d0a9e04dc4918961049a256a09bc3b9088e04dc2b6854f03260ee4223856b09ee01cc097802f120e2404475800904c6031c0928245063e02a417e830e832719f432981930cf104de2b6854f0de61ce439980f70e0901d603a81e6817f180c38786dd024e1b2203ac075016f0cfc043c3e103f206442308545041e1ea4014407580ea0a7c10b83b9088e15ac27b8087016e0eb41f3886f10b61f4c35c888d0c52098c03685af0b5610341f984ef041502de223856b09f615b427a80b7017e089425b8136844b1c543718609024e1b3a05fc7f70d46188403987e6816f111c2b583e7016e056c17c822d0436089205bc7f30c3e0a7435040878772111c07f8087115222b41f688b0810f0be40548279052e025c1228087016e1a04074873a816f15cc23b8539016d021e33080e90e0901d614f808704a209541868074810f07e42e98087017e0a2a14fc21707b10a7603987e4852f1ce4056867c84f31c4c056866884e3229445083e7114509764ac83e712b9093607b8934832703dc330405d83ea017205ac437032501ee05a828c80eb01ec03a40e9886603a2043c07b010d08be2a781cb072622bc3aa874d048a10c4020421d8c1a13e430c421b806e068c239421780ce079a0f8c247072a0ea20f5c351146506f61738ca6835f11342b684f50a9e0e4c18b88ae82f70d4c408416787d2207a05ac07f0589019e0f181e100cd028e2208427016a06ba033c3cd03b6028c033412d870a22bc17140a3876a0cbc0bd844d051a15b4122854f05da0e14457812c8107120c382406780ce07e41e681db079e0f4404183b5005e01141bf80eb030211242b584fb0ada153c2428133049607c41f482171275020e19f841d084e070c0de81eb0792059c29082f50106028a0f8c9f511c20e4443f41eb848a0cbc0c084490ada153c24241bd8852070c1874067879a019a075c27905b206f41ac80eb10a506f635686b70d56092c2de40eb86b2189443a80eb108906363728359127505ee1308307054604441c882ab043618ca033c3cf00cd04b612e812d02f5058e22c812d837a0a7a033c1e303b6019a083c10703e1019e0f08067094a11242b6854f076a0d8c09680bd04fa0c3c12288af02c622b2096c4a5089215b4283846d025a216c314884d116a05b6101806c82c729741c8890e825b04b41b840b980fe0a3421e804480cf076c03340b584e20f22033c3d1076a00bc05a806703ca02e41f4833b0302111c2bb84a10ad632bc0c6884b11362164053888a817307940c0833b088e15cc23f8163017210aa0b1c89f0eba0bac42f4067816a0f441da802f00ce07840c084470aee12841f4816d0302111c2bb84a107222304243876c80cf07840c084470aee128422c8163116218b43ae885f04620654122821d022a0a34097806682c7111c2bb84a10ad613ec2b6848903d608c42bc8393048a0934146822f0c9223140b18946845f09bc08a86d3025e18f20c6c22f12aa25040c688c0845f0e4415584870ed107ae4b48577094215ac27d8487091102d619780b482db212c24b875a816b0ccc1da81e1016a01fc151816d090102d60f08467041e0c1422080b503f602f418782c903d600a466182db065907ae0fd83e4816b11342b685570a9e083c18283b5045e07ac05a82b900520de415185bb053a0e4c0b6849907b902d61c783a107460ea405a82e083d70a5c1cd839108b100b601681ea88570bb421984470ada141c0b681fb023200b42cc416d8866111c2b584fb0b760de42a9842b07d605b46b541638352035c1818162893305ac34583570ead08be0e1822f061d125e42c819519e112263c187730c2e049c3d24487832a0874244857e8827031c209843e890b04cc45784830e3a0d44382448386a60d644e744818b4e0d5c2df438184de08dc1008117020e1a4409085fa845f0914226856d0a9e0c1c14482a3115e0e04117867300e623ea23cc67112a6049c47c437791320d5443e42e386ee0b8a239c0ab02c50e6e364835711f1058e27d80c703aa04fc0b184d708460e6c180841488e30c0424c446f88aa115c0c4446d8d721cec34b86e309f21b3a099c13306b21742161c34f0dfd093e05e836b04a6093c161442f81fe1fbc3ef874709f21f2a1dcc42f0771116613b88a6887b094c12781ae88730d5442244098f3e0d543db42178cce271c09388e6814303fc0aa815b0bee212a038c07100de085c0504307860e1aac1aa86b087ef05ac42443b9886210cc44443b786a20d5450a4225844a18121d6c6b506b221f21c1c3d3003d0dfe1bf870706a21c7a1bfc35906a62742096c3590cc604b44fc4371926e0d643714363949222943dc890304de25721a6c88106b21ae21a5c81b06b21a8a19ec69b06a21a72189c35906a621da183c35706b221e216cc88506b21af2169c87b06a2224a14fc2d3053d05ee42b8897114e189c0bd884885a715a41c881350c690a7e1c888f8852f1acc1ab889683d707ac47c427b912e0d5443d42798d660d6443d427792be292c3dd890504df05ac2a942658fe20d543f6423d90620d5440b422d93820d64388422586b2197a111c49b0b0e) (q (ReplayFast.packedGroup 6 0x5f4016821706ee085c1dc84470ada153c4578245081e00e4016855709ea01d40a880e7078203e40d3843910f2092415b800d0a56139c0b74075805a01b4039c3d707ce1f4a016c06d07aa01d410b83b9088e15b42a78073005a025c05080b705190286016809700e6028406240b7848a22bc06240a1835e099204bc02d00e601d403682170772111c2b584fb0ada13d44ad89611282025c3be80f3051a028204bc5c9012e079a016c07300ea01b410b83b9088e15b4283854f016e041c075802d024a0a641cc856b09f615b428380d7043a049c085c7e3069e1f82016c0bd03f60a3412288af005a0462075c10b115e03ac122828c820f02dc039807500da085c1dc81fd0d0e025c14c8107088e04441cc80d706310446223856b022a06bc11e4107888e15b42a78107048a22bc4df83551401041e223817f0732035c4108355101d03ce122800913c60d5423c40df8402245205bc0730709025e0fe824e80eb01b403a8339054501d6036821700ea0ee4223856b09f60ce404b80b70c020d542ff4075867201d438683550df502de1ac83570cb5025e09385ba80eb0d641ab89bc80e70ce4036c21700ea01b4435886d003e0f4c1f3886e80db01d403681e6808f0f8c0238097073e0e7405d80de80db01b410b83b9088e15cc23b856d0aae153c13e80bd00f60c3c12280f30ace01cc457888704e2328405b875910f60ad41fb83dc80e715b42a78073114503ce45088af115101d6036821700ea0f6c07987eb124624840d7891f07a6082a079c21700da03cc03a83db0772111c0838111003e04dc1e98198826f15ac27d856d0a0e09bc1d5860e82230ee4223856b09f615b4283865307562342083c137135101d6079806d042e0ee4223856b00ea044410d8193040a05d41e98399088e15cc24582630786057c1f983e70ad6041c3bf820902b6054c18183011a1905d6088817507320ee4223856b04120bfc0d7894a840b15b428380eb127a0f4c102421b888e15b42a7827d017a01ec1878245115e25641f8895e80eb01d40f340eb835e10ba03ac0eb00ea03cc03682170772111c2b6854f04fa02f403d830f048a22bc0eac3f104ed042e3d084f911d101d607580f300da085c1dc8447021604941e984470ae611fc2b581d5043601d433f8611194e0b9c32f421b8ae611fc41d8749194e0b9c40b41d58ae611fc3d18a0b194e0b9c4e04125888e15ac27d856d0a0e05fc08a81af043a049c3f241158cee01d441b410b8ad613ec2b6854f04fa02f403d830f048a22bc08a40eb80da085c1dc84470ad613ec2b6850703ce09f405e81fb061e0914075807b023200240778237120103ce03682170772111c2b584fb0216049449189211232138c31f839907b61fac0d1820903aa0c040af848d01e5082e1f38924824b042c03682170772111c2b58125070607f42b685070772007c1f1807b0b6604dc0ccc3e711a504de4038651026e260a092c4fb042e26a44c28653018e049405b80ff0a7e26ca092c9af07da26ca085c06d042e0ee4223856d0a9e15ac0858111024a06641e9820b0436098c07983f10c91086e49e84c71255082e1dc84470ad6064e0c987f28333085c1dc844700da042c0888125020e068c0cc80f9040a0f9c17f894e840b0f9c4a14199842e0ee4223806d0216044409281070ad6064e3218075127d04962b6854f017a02dc1b5807b048a22bc12e41118772111c2b584f709f61914266894102222582085c06d042e0ee4223856b09ee13ec2b6854f021604940f340f389ee13ec063831f08260bfc079417f904606bc50141378ada13d42b581970436331a092c27d017a02dc187807b048a22bc08a812507ce098c481867b0402104a092c3e7140d045633b8a03024e23fa085c10b016e079a085c06d042e0ee422381e70ad613ec2b98477042e09f405e830f00f60914075800913c6281429c8a4881d72824075867c820f1fcc1f387f681af15b427a856b0782082203ac15b04360be2036c21700da01d406b85a506b221f41f383d30699035e03a82170d6a1adc1f886bc80eb0cfc06b806d00ea085c1dc8447020e042c10b83d306b20dc41f3893282170f4c2b683590ad613ec283838102160f9c471410b8cbe04bc08a410781ae01d410b83b9088e15b428381070daa1a3427c86c081af0cfc092837d01ae042c49141258de61c1406b83550e5104562bb84a113d604543cc410781ae085c08381990dbd041e03a806d01ae085c1dc8447020e0f4c0c941078ada141c34a84f90d95035e10b83b9088e15ac27b84fb020e035c4a08645099a04461318413064211744b440d7842e0ee4223856b01ae0df4085c2170772111c2bb84a10ada141c1ac835300ee2382083ca090cfa2584075c127120d035e27b84fb0dc2181c39c871304c6104c102873e80db01b419f40bf85861bf2036c06d01d6007a039c0f710fd01b603a8217026e007c03680bf02160ee4223856d0a9e131c32084470ada153c4578245098e0e4c28388bb01ae0bf418780a903521dd4495816b020e0492036c01f017e0d64036865d00e604bc088890480db0ee4223856d0ad613ec2bb84a1017e0d642ab85070a9e103c0f88353070218c4097806d044205fc269419987e21b9205fc3b9088e15b40cc801f088e15b42a780bf0c06131c2ff40bf888e15ac27b84fb0ada) (ReplayFast.packedGroup 6 0x270a04bc0bb023d00ee0fb803a80270e1400982fa810f1f241aa87cc810b0ab41cb4083903e06f4406407f83d627d2037c07f010601bc1f4870a80df0d4c19d806e80ff0d441ac871d07d21c8a037c877102203a432c406993de0f9c4fa40618ade04540584043825a0d64136401d8b3e299a009c3f1018900460ed801107a6078400980050305004e03081e10022021c05181e10026245c52687c5028a297c4fd850b091e0a8451c4013802207841078061003a010c00881fb00c20ce419780bd051a047c00980890285010e04081c0803b028c06380690086028c030837d003a01bc39e8699010a1cd2037c12f043e09d428c80f10952048419789fc80d3010c051806106fa078c31d86150c5601a4080868300160fd4283851709a2087a034c1e30146049a021c0610022078404381e101462174461896d03c6191c03080430a1212a4090832f128901860f08005030600440f1806f00c229140348169095615c2030c1e1000a060c00881e300c2290447e889d147a19d40d480850f6a12ac0b4807f0b5902160d4800b02d601fe284850b093e12a4247858907ea10fc2958ccd068611ea030c1e1000a0182037c1e1000a10644ab4069922e1a2445b81350a0a3292030c355069e274a02ac06104660a14147401183c2001406d83cd0022078400280da80230f44008404f946a0d444fb4043800a259c42e87810016230a00ec6d106b22392008c3d9003a015400881fb00d2071c20e8427009e047c02f8043079101a605e801080ab007400881fb017a01bc0e3401d851a004200ac4751445004603f81e303c2026c051809f041e060c040832f0612060c00e8013002a004406c80fd01d602140fc806902f2025c02a80ae810b060c10781c7083a109c1e482590a42010c042803d024a102c1368136813f083c0c18081065e0c3c1458457084a106c04f83c905ba0b541c640a383c2001204dc07f03c2078c0e181c5065e0c3404d820f003a00140c180810282035c051813107d203720a0c3c5078e0c2a098c1410d09035e6288b5f0502314a063c6bb06b2220a04bc0af092a025c1bf8269018e114c17380d68147284434480c7116d01fe03f83d880df07ec0ad806e80ff078409881e302a60cfc05e8045051a01fc051815b807a047a0a9c3b5055e098418383910b75051600287c5000a297c48b896d09f222da075c0eb0d0504c60fd81308287026423e80490a1901be0d88119023e34ac037821081f3328c07c41419166031c507413793ee2714441879d13f624e40ca841082630014157412d8e120d4c4e941278c160d64332405b8316037c02d832c81d703ac342412589b6061a08ec0490285045e1408c80821b015c1df4053821a00840294035822e00d414082851931045e64b8ba50506325208ac2850506323a088c12b055103e64da897b05d2267a01acba704fe2ea2019c035006503ce07980f8820f140c17b410597122e2c13f8b8681f32e4c5c7827f172103ce079828505063212079c291191502c65cf827f174100d601a80b081d70fa434440b1816226da071c2e513ed037e0428a8881bb1cf41a98a30806700cc4d940d793760d4c37d40c5876e27341a789d8817f08ac05f835706a62722057c0af06b2156a057c68f06a61e5203ac0af06b201d2057c8d906a61b0a050c10511b901b62ac8031058d00b60cf81e903dd001603680c5005a0cec002838480f70144026818e80ef112c295407586a21b12002c02d03c60012033c07b067900160368319005a0cec0338075005a03740508433089215b42bb84a10a0e00141ab835906a601dc46d4005874e001412040a180ea019c01680dd074e04042cc800582b610cc224856d09ea331c01b81a30ad613ec283826f040208dc2a981d3012a05040ae8005015d01ee1ac817a80eb00b419d82e3035e0c62036c33b0059019e016833b05d900b6016806700da0284197889a80db01b40338307005a0cbc03381e7051a091403d844d0ada153c03a40c587f20e2a036c32f0059019e016832f00da03ac0338131022e038a033c0eb00da10cc223856d0a0e153c01680c500ce037a062c0c501d601b421984470aee12842b6850709ea00b407f80d7032d0316075806d0866111c2b6850703ce019c03d80bd018a0fec11b40eb80da00b4197895506aa24d2071c6cd06ae23ea06fc07b065e038c33c8a3b01be2402071c28d017a07ec122811914e603bc11b890681af0cbc06b811d11f60d5447040d78f62184c139876c818b0a3412289010012241a036c1e700ce01b4016832f018901b6036807b03cd01b6016832f03ce019c03680c584c20fc40a2406d80da32ac2b6854f018a00b4146832f048a22bc0ea8162818b00b406280730866111c2b6854f005a0a3419782450259031621984470ada153c0168067115e0914146832f018a038c1f38144818b00b40368433088e15b42a788af048a0cbc146850703f20f842d985ba80db10cc016806d065e0312036c4470ada153c01688af048a0a3403640b780ae00a2039c32f051101b619782a2805b00b41ea806c805b00b4039806d0672226c050c35510fd01ce039802d00da0ce4183409786260eea039c073005a01b410b83b9088e15b42a78339051a091403ac8af04f501ce0368339005a01b410b83b9088e15b42b5827b00ea08bc03987ce80eb)))) (q (q (ReplayFast.packedGroup 6 0x148c1138455028d0076001801d0042008c231832a80470c14187801d046a09440108331065e00041ec83330b220a5408e401d86620c14187832f0666000402f825707a60bcc2c8801300ee012c00e80968007000419980ea80030ccc1988001004e08fc182800308a20c3c012819080070004182830f0006008c2ac802704ae00f411f832f007d008e11f80030002009c18283d907c206240c88023061e00960b280b68047111418288f102960e9411c830e80030094011800308a20cbc4788051000202fa012c02700460f841ec4023804a111400181d9006a23c4011823f065e009c182845b03e6119c01c814b08dd00e61e783a48047000c01a8025047e1114011845b03b2163c2374035804a08fc18681c906220cdc1af82df007200d4114819115b604f44a88095095e108c09f8348806b00d465c80b6806b1114182832d198602da012c30d01a20cbc07d80bb060a0c9c192823f03ae030c03d80a9004e000c0be802506de0ff40408079066a0b3429b4025815e07240be806d196e0f6420381dd006a0d94226856d09ea0094071809103de0c62012c025010a04141428116806b0154071806301b202b2013c027065e08fc53481dd07a6119a013c0b707c60582001c003060a0c3c05481ad065e0684083402580aa00d403080f3004e33041334003865e02fc00181b3036a03f40268025046a08fc182806b01a601246b7406b836a0844186806a81fb0cbc11f830d007f047c05f4003836a08fc197803f04a600f40b982f3023e00b407e807700060ac2083c365089a15b427a81bf063103ee19780be81f30c642fb859881e3103c07f40eb8022079a074c0e90c7218f41f4863681d30f4c31a863701d215b42a783d701c6131c31840e98c7a333c31d40e38ca6038c18d8657079e0fc432840e387d2195a02fc1fd00bd038614d803387a60f3401940dd818a0fa407f40db86720bda06cc9b107e226e206bc79b07e21e6206ac7710f8a080c3c040c7846203fa062c49d105501ce039856c815f02f41b540ad94560d444f640a3802203fa017c0ad005e26041e980ae805f028c4c1898b086a232401789890163080c0e5857b04760fb40bb402f874e24640ee802e815f261c4c283e9131502b600887fe814726144c583cf07d2261a050c00b0009027e0aa81a5075d025e6078b7f01c230e2046c1cb0275000e0018c63000617e4603408b8176042418740878f260554406408598fa31fc141810480ef03e452180e31369017e02f809680a30144135407389ea141c02c400b8022002a037c463025101660f7811b01c9002e03782fb00e601dc0be800b06aa0d3c43b805911b101de00583550f921f7403b808c80b3333c2b584fb0ada141c21682070b62021a005c00b00de01cc02c808507d2333c2b584fb0ada141c0be889b11f6081c043c0e707661392042c3cb13b90166037800b00e605f441983e910661f34667856b09f615b4283842d0fc6081c0d4805880ef0d841aa881080e701bc18c81cb010901be19c800b005a0efc06f806f0256084a037c0df08ca12b41548106801700b4231800b00cf0f84094801f921202da005c06f0016007c219813b00e6072c2d88772803f019c3eb400b87ae0e9c037801f011601dc1e78ccf0ada141c216800b071216c407387bc801703fc00581ce80ef333c2b684f5010e01dc2fb408b999e15b42a7810b07121db4263876280ef0e9c04385c706aa0e243a9406f805a118c1df808b00ee0ce4197818100dd01de01683bf03fe118c2bd835d00ae12b42028cb480e7072c3e0406783961d7202cc5ad07da33cc0e8402d8022019c009859500ce004c0398059126220543808ccf005a0282039c0670026165403b801300ce01cc1ac870f086211242b58caf0e1e1b2409c8718805b15b42bb84f50a0e1284016407380ce004c039407780b2004c089806780220164033807704c2333c2b6857704860a8c2dd84f50a0e1284101802d01aa1bfa03bc06700ee207c38588e7034a027c218832f138d027e66b80ad058101de0338059199e15dc250856d0a0e13d42b5842d01460d4c04f8077005a236203bc33b00ed028e382869b030a1b0a04fc7ed11760324056833b0c8101de3ee816d0c39019e008806680eb069c03b406780ce028c0e580c106b2054403a809f015e08c4218842d04c20cbc38b40af86f21cfc19780cb04061c4c2bd83691a3d028e02c8359031a1b842168231013f092c1158339070d016602c80be81370b9c3e8807f88863384143405983ba0162037c447079e026c2b640598676004c0998059002601fc008806e80ff027c25284470ada153c27a80a3115e02bc19c807e815f198c44084b70e0d028e340873b096e22b204fc011069501fe125801e80b30f3c02c81f507c21194113805703e501a622a811080b3004c03483d700fe004402c409b8a9e027a03fc2890876111c2b6854f013601fa034c01306720044099843b088e15b42a78069013f027c067807e813f207c41e80f71019026e21d84470ada004404d407f8f7e01fc3c9409b819e090a03fc0f70f3d01a605781330712019a02cc289015e0e241214013879a004c19c83d3065e027c0348059089215ac27b83e9013501a603f806907ce07b204dc4c901360d4407d409f896a027c1a88ab6813f27e44f883f113d5026e4f489cf0a8e) (q (ReplayFast.packedGroup 6 0x108418783f10152237c0f78816803b238c01080c4801b11342b6850709ea238407f8935007e27d2004c04d001a007400481cb007900860cf802f151d00360068597001a1dd4004800d00221d0c3af80a1089a15b42b984770a9e1dfc073804906721dec1d48051000100360048021007a0024226856d00521dcc01084f503de00c42a78035018205640a887c3089e15cc23f8d0d00560024016844d0ada13d43b981ef006203040ac81510a9e00d400684e708d234843e1850702020b441f582cf0aaa14b407a834702920cbc3d2402b8056100a01ac1f1006900c6055833b0c2d00a60048021005a0284226856d09ea141c2b58caf0aee1284060802902a21dbc1f6876b085a05642a783ef1a360f4400081df03e203a468682bf02a205640dd80ab08460cbc1ca84710ec900a608082030192032c0728a8f19e2023c0a684c109ce13c42aa83e903350086226856d09ea00240088021081216641f48319005203e2010c7b30f8603343b74009879e002401880228013008400e80cf001100c61a880d70f3d002600883cf007200c43f680090fe500e640f883d00130124004403180620ce421680010496031a018c3ff0e8a1f7440b820319ba083400480310af6055c0a782f105a20fc400080391a36091c0d58422807b00b4008844d0ae611fc06280470e960ce401e4047814211342b680c50ae611fc23b854f02020fb419c8001008e012c3f687f30092026a028c2e700fd012e226856d0a9e07c42bb84a10ad632bc2538203151e33c41f483df05a21d141a8804900ba0ec2023c7410fb206f43ee403188d615ea017c345004500a60a88054804f086402b802902fa01e46b48d71077a0af40ce4003867207741df80df03ba0efc2b083bf0006015c00b4003877e000c08682f7117a12b4034837a800b004c002400b86a2008a002c00b000900961b380228017002c01180ed03ca00940058ccf004e008c2b584f7065e0d444df81710cb9009e00582d2804b002c17140238046011c018802507120162012c02507a600c4017802702d6011c028894b0022032c4134027804e0092018c02507fe014c01880530066012c0fe8047089a15b428384f500a20164009803f129501660298011004a0f4c4134053802200bc023844d0ada153c02c805b1022131c029405b805e011c226856d0a9e22bc12283930ad610b40204059805e011c226856d0a9e2364263800106721662025c76700a21ddc023844d0aee1284678802507fe00bc1fa8d4a805f012c02c8047005e028a02cc04b143e011c01283cf089a15b42a78059139e289c07b803480b301640198003008e11342b6854f00b6011c0128033079e10b44e48599142a02c407b83190172000202dc44d0ad632bc1aa88d9014e26ea02cc0511299009602380130046009402c801107d220aa02cc0a3004b00cc01281fd02fa011c028844d0ada155c28384f50a9e15ac011842d00b2253c5178a2101820e4c4578159048a27441e0803f04920adc03a841480b3016c02c88f280bb10046a48d1b09220bbc03282a70575016e023802300a200cc01281fd089a15b428384f5007e0fa44a64025804a016c025805d00b21eaa02ec0470396016450f405b804a004407f805987d2008a012c025002220aa012c0470372004c0124055999e15ac65780cb151e0b4468f405380020ce418c405180960144171804b00a223bc0088827008e008c01981f7077e07fc0398cce80a3011c026c1dd0015012e00980468093092c01a40478046011c1f88a30808f02b41e78a3507d228c2021c2e7000100e62bb84a10ada141c67884bf0a3500d619c8000806700b40214031804e23d2017c7ab0712287a000c31d00220004019829b005e203407f83e900620c6a017c31d00660a6c050844d0ada141c27a8001005e00b401a81fd0062077418d83e9124600fc4684035863a00cc14d802f085a072c226856d0a9e15ac3c788af072609140208034805f00b414d844d0ada153c4d988af048a0e4c00880c1010e13d42b58003078200bc21880a511ad0006070831d0142004404982d700020c6c1e7829301ce040a000c31d089a15b42a788af048a0e4c00882d70ad60e9c01c8001005e10c4020810280730fa401c403f8406016201ec0830ff500e614d801d0f2500d63b0801111aa0a6c46b83890fb500c61e780110062203407f83f1100d00c6018846102aa00b4033878d01ce1d82018c0c100222034667856d0a9e13d4078840f0bee2342013c3d311dd009641587ad03962882011c023132e0ce40134023947200940e48011105e00c41e68a250046092c4ea4031945a00444178013144a039c47b4025804a004c5124027862a2872012c0a11471008e44a8a3903961ebc00089ff0b7a28ca010c56d08990076008808d00220e2418c401b81f6000e00e823f02320cbc00d80bd01520004001820f00de00841f183650016008c42385988047037441c4003847e000c0108455044d008600d801d047e0c1404580bd0166008401185a900610086198801b00de0c342d480208047000411f830508820ae40e681b680370074199833100020c14197830d01d6105c02e801b00b6014c014401b86be04f40808259064e0c8c661841f05be0dd42a484df09860ef404e801a8043011c1ec401d803a043c0c38333000203ac00e810f047e) (ReplayFast.packedGroup 4 0xa1c000404984b6000201dc25f0001000e001803a802f005c0194027840600aa00fc24b000100560d281a30025003e0fa846307c2005400f800e802b009c05f4005800a0052023c005009d01160028494808300141b9403f800a035201ec0050a9900e60028364806b00144e24031800a24e2017c00513ed00b600287f8805700143f44029800a1f52010c00513f500760028916803700144724013800a213a006c0051081002624980058026008c002844d0ad632bc2b68507001200441a8893111ba205401089e6800b077400240098016013401680a1001207f400e844d0ada153c27a801b085206840d68029001a22bc122830f015207bc0b340298fba23840df82b3115d006e00d801d002200240fe83e90019006e4fa8045103e11342b6854f115e09141c988e7089a15b42b580090036010421889c6803b0074004802d00520f3c013893b12660fc449a4027804e01ba014c01d009a24da00ec029003a239a014c01d005227e41e780e713dd00a600e8011103d0076667856b195e15b42a78009003600740148393115e091401680af0b3210b402083188053270c4ed80a711c100766678577094215ac6578009003605f400e89c311c22a3c67883691a950076667856b195e15b428384f50a9e00244578245005a02bc00e8017079e))) (q (ReplayFast.packedGroup 3 0x3c002800706a20ce401a82030021005600580348027002c00d4011886e00ec0248011004a117a008c58309ea17dc0f78151006e02ac686400f80220102006c00300220034013802c8007000c01c4007865e00e2001c033000e000c0ee83bf095a158406f80da800f0efc00184ad03ee015c26c400380220d740ee8033000e0efc0ff8561000603bc007800d00520854015400f801e0ca4279801d054a004a007c015037d001e05484650096003c019858d03ee0464027809901120c3c00c8123000d013e02580a9006607dc08c858d001e01f418781dd00e2147a026c3510041012e004802306a200bc1f480208003) (q (ReplayFast.packedGroup 2 0x440008009000a080c1e7803c800b001c00680050042007400f809e800f004c0038015001e10dc0118367044602d2000c001001600bc00cc3e9001100060078005004212d400f8043000214a42a788af001100460018010801f00e419d800f00270134011400f808a000c0078011801600c2007c0230026) (ReplayFast.packedGroup 1 0x1800107a6011a001c0190025000601c833900720004230800703fe000c1f085a1002d000e0038003007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20601 : (runProg 6 (evenMask 217) (s20601,get4 s20601 0) p20601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h55 h64 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s20601 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5355 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1554,Z5796,Z1554,Z1554⟩,⟨(R u55 Z2888 55),Z7050,(R u55 Z2888 55),(R u55 Z2888 55)⟩,Z4744⟩,⟨⟨(R u71 Z330 71),(R Z5461 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨Z3337,(R Z7547 u82 82),Z3337,Z3337⟩,(R Z4898 u117 117)⟩,⟨⟨Z652,(R (R Z5573 u93 93) u117 117),Z652,Z652⟩,⟨(R u57 Z2097 57),(R Z6452 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3578,(R Z5006 u102 102)⟩,⟨⟨Z1079,Z5674,Z1079,Z1079⟩,⟨Z2463,(R (R Z6790 u68 68) u80 80),Z2463,Z2463⟩,Z3881,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5383,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5825 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2959 121),Z7145,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4796⟩,⟨⟨(R u65 Z427 65),Z5494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1879,Z6172,Z1879,Z1879⟩,Z3386,Z4947⟩,⟨⟨(R u71 Z742 71),Z5593,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2214 u44 44),Z6592,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3642,(R (R Z5034 u109 109) u124 124)⟩,⟨⟨Z1235,(R Z5692 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2547 121),(R (R Z6832 u68 68) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4038,Z5279⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5417 u124 124) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1701 65),(R (R Z5848 u117 117) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z3058 121),(R Z7210 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4827 u102 102)⟩,⟨⟨Z487,(R (R Z5517 u93 93) u117 117),Z487,Z487⟩,⟨(R u7 Z1984 7),(R Z6252 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3447,(R Z4967 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5621 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z2296 46),(R Z6731 u68 68),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3750,(R Z5194 u93 93)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5720 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2633,(R Z6888 u83 83),Z2633,Z2633⟩,(R Z4394 u93 93),(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z5443 u102 102),Z294,Z294⟩,⟨Z1771,(R (R Z5872 u124 124) u127 127),Z1771,Z1771⟩,⟨(R u126 Z3304 126),(R Z7300 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4855 u102 102) u117 117)⟩,⟨⟨Z548,(R (R (R Z5538 u93 93) u102 102) u117 117),Z548,Z548⟩,⟨Z2030,(R Z6356 u82 82),Z2030,Z2030⟩,Z3519,(R Z4987 u117 117)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5643 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2404,(R Z6756 u68 68),Z2404,Z2404⟩,Z3829,(R Z5223 u93 93)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5737 u102 102) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u126 Z2813 126),Z6923,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4610,(R (R Z5332 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5360,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5807 u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R Z2928 u88 88) u119 119),(R Z7073 u80 80),(R (R Z2928 u88 88) u119 119),(R (R Z2928 u88 88) u119 119)⟩,Z4748⟩,⟨⟨(R u71 Z364 71),Z5476,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6056,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3352,(R Z7609 u83 83),Z3352,Z3352⟩,(R (R Z4903 u124 124) u127 127)⟩,⟨⟨Z657,(R Z5578 u93 93),Z657,Z657⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6472,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3593,(R (R Z5010 u102 102) u124 124)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5678 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2486 108),(R (R Z6799 u68 68) u82 82),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3886,Z5251⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5393 u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1659,(R Z5829 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2963 121),Z7155,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4810⟩,⟨⟨Z440,(R Z5499 u117 117),Z440,Z440⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),Z6188,(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,Z3415,Z4954⟩,⟨⟨(R u71 Z749 71),(R Z5597 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2226,Z6644,Z2226,Z2226⟩,Z3653,(R Z5038 u117 117)⟩,⟨⟨(R u57 Z1248 57),(R Z5698 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6851 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4080 u102 102),(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5425 u93 93),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1718,(R Z5857 u117 117),Z1718,Z1718⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7227 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4837 u127 127)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5523 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3471,(R Z4973 u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5625 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u46 Z2304 46),(R (R Z6737 u68 68) u88 88),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3760,Z5203⟩,⟨⟨Z1341,(R (R Z5725 u102 102) u109 109),Z1341,Z1341⟩,⟨(R (R Z2665 u83 83) u119 119),Z6893,(R (R Z2665 u83 83) u119 119),(R (R Z2665 u83 83) u119 119)⟩,(R Z4456 u117 117),(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5448,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1788 u3 3),(R Z5968 u68 68),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z3317,(R (R Z7416 u80 80) u83 83),Z3317,Z3317⟩,(R Z4872 u117 117)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5553 u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z2044,(R Z6376 u82 82),Z2044,Z2044⟩,Z3545,Z4993⟩,⟨⟨Z1023,(R (R Z5649 u117 117) u127 127),Z1023,Z1023⟩,⟨Z2418,(R (R Z6764 u68 68) u80 80),Z2418,Z2418⟩,Z3854,(R Z5228 u93 93)⟩,⟨⟨Z1461,(R (R Z5743 u102 102) u117 117),Z1461,Z1461⟩,⟨(R u55 Z2827 55),(R Z6939 u80 80),(R u55 Z2827 55),(R u55 Z2827 55)⟩,Z4650,(R (R Z5338 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5365 u102 102) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5816 u124 124) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2946 57),(R Z7079 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4779⟩,⟨⟨(R u1 Z395 1),(R Z5481 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u108 Z1849 108),Z6108,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3372,(R Z7707 u88 88),Z3372,Z3372⟩,Z4928⟩,⟨⟨Z684,(R (R (R Z5582 u93 93) u117 117) u124 124),Z684,Z684⟩,⟨Z2189,(R Z6508 u88 88),Z2189,Z2189⟩,Z3610,Z5024⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R (R Z5683 u109 109) u117 117),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u57 Z2509 57),(R (R Z6811 u68 68) u83 83),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3994 u93 93),(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5398,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z1674 1),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z3021 57),(R (R Z7189 u80 80) u83 83),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R Z465 u42 42),(R (R Z5505 u117 117) u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6208,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3425,Z4959⟩,⟨⟨Z771,(R Z5602 u102 102),Z771,Z771⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6713 u68 68),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3670,Z5042⟩,⟨⟨(R u121 Z1271 121),(R (R Z5703 u117 117) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6863 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4218,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5431,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u106 Z1746 106),(R (R Z5864 u117 117) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z3197 126),Z7257,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4844⟩,⟨⟨Z535,(R (R Z5528 u93 93) u117 117),Z535,Z535⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z6304 u80 80),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,Z3491,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z873,(R (R Z5631 u109 109) u127 127),Z873,Z873⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6745 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3780,Z5210⟩,⟨⟨(R Z1363 u28 28),(R (R Z5729 u102 102) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6898,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4518 u102 102),(R Z5323 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5452 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1805,(R Z5984 u68 68),Z1805,Z1805⟩,⟨Z3321,(R Z7461 u80 80),Z3321,Z3321⟩,Z4883⟩,⟨⟨Z609,(R (R Z5561 u93 93) u109 109),Z609,Z609⟩,⟨Z2073,(R Z6404 u83 83),Z2073,Z2073⟩,Z3550,Z4997⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5655 u102 102) u109 109),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z6779 u68 68) u80 80) u82 82),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3861,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z5747 u102 102) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u55 Z2836 55),Z7002,(R u55 Z2836 55),(R u55 Z2836 55)⟩,(R Z4670 u127 127),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5369 u102 102) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1606,(R Z5820 u109 109),Z1606,Z1606⟩,⟨(R u121 Z2955 121),(R Z7102 u83 83),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4785 u93 93)⟩,⟨⟨(R u1 Z402 1),Z5489,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6128 u88 88),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z3378,Z7777,Z3378,Z3378⟩,(R Z4935 u124 124)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5589,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,Z3616,(R Z5030 u109 109)⟩,⟨⟨(R (R Z1204 u20 20) u23 23),Z5687,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u57 Z2518 57),(R Z6821 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4018 u109 109),(R Z5263 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5407 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3031 57),(R Z7197 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4823 u93 93)⟩,⟨⟨(R u106 Z482 106),(R Z5509 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1937,(R Z6236 u80 80),Z1937,Z1937⟩,Z3441,Z4963⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5606 u102 102) u124 124),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6719 u68 68),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3716,(R Z5047 u117 117)⟩,⟨⟨Z1288,(R (R Z5707 u124 124) u127 127),Z1288,Z1288⟩,⟨(R u55 Z2626 55),(R Z6875 u68 68),(R u55 Z2626 55),(R u55 Z2626 55)⟩,(R Z4252 u127 127),Z5300⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5439 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1765,(R (R Z5868 u124 124) u127 127),Z1765,Z1765⟩,⟨(R u126 Z3208 126),Z7269,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4851 u102 102) u109 109)⟩,⟨⟨Z543,(R (R (R Z5534 u93 93) u102 102) u109 109),Z543,Z543⟩,⟨(R u71 Z2016 71),(R Z6328 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501,(R Z4983 u109 109)⟩,⟨⟨Z884,Z5638,Z884,Z884⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6751 u68 68) u83 83),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3806,Z5216⟩,⟨⟨(R Z1393 u83 83),(R Z5733 u102 102),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R u116 Z2713 116) u124 124),(R Z6906 u88 88),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,(R (R Z4550 u102 102) u127 127),(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5457 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1816,(R Z6004 u68 68),Z1816,Z1816⟩,⟨Z3326,(R Z7471 u80 80),Z3326,Z3326⟩,(R Z4890 u117 117)⟩,⟨⟨(R Z646 u93 93),(R Z5566 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2081,(R Z6424 u83 83),Z2081,Z2081⟩,Z3570,(R Z5001 u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5660 u102 102),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2452 u127 127),(R (R Z6785 u68 68) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3866,Z5240⟩,⟨⟨(R u126 Z1544 126),(R (R Z5751 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u55 (R Z2848 u23 23) 55),(R Z7040 u83 83),(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩,(R (R Z4720 u117 117) u127 127),(R Z5350 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5356,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1557,Z5802,Z1557,Z1557⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7059,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4745⟩,⟨⟨(R u71 Z331 71),(R (R Z5462 u102 102) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨Z3339,(R (R Z7581 u83 83) u88 88),Z3339,Z3339⟩,(R (R Z4899 u117 117) u124 124)⟩,⟨⟨Z653,(R Z5574 u93 93),Z653,Z653⟩,⟨(R u57 Z2099 57),Z6460,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3579,(R Z5007 u102 102)⟩,⟨⟨Z1082,Z5675,Z1082,Z1082⟩,⟨(R u46 Z2469 46),(R (R Z6794 u68 68) u82 82),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3882,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1633 92),(R (R Z5826 u109 109) u124 124),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2960 121),Z7147,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4801⟩,⟨⟨(R u65 Z430 65),(R Z5495 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1885,(R Z6176 u80 80),Z1885,Z1885⟩,Z3388,Z4949⟩,⟨⟨(R u71 Z745 71),(R Z5594 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z2220 108),Z6620,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3645,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R u57 Z1239 57),Z5695,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2548 121),(R (R Z6834 u68 68) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4042 u124 124),Z5280⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5419 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1704 65),(R Z5850 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z3059 121),(R Z7219 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4833⟩,⟨⟨Z493,(R (R Z5519 u93 93) u124 124),Z493,Z493⟩,⟨(R u7 Z1986 7),Z6260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3449,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u1 Z819 1),Z5622,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u46 Z2297 46),(R Z6732 u68 68),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3752,Z5195⟩,⟨⟨(R u92 Z1317 92),(R (R Z5721 u102 102) u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2637 u52 52),Z6889,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4408 u93 93) u117 117),(R Z5311 u127 127)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5445,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1773,(R Z5956 u68 68),Z1773,Z1773⟩,⟨(R u126 Z3305 126),(R Z7302 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4856 u102 102)⟩,⟨⟨Z551,(R (R Z5539 u93 93) u102 102),Z551,Z551⟩,⟨Z2035,(R (R Z6360 u82 82) u88 88),Z2035,Z2035⟩,Z3521,Z4988⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5644,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2407,(R Z6757 u68 68),Z2407,Z2407⟩,Z3830,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5739 u102 102) u117 117),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u126 Z2816 126),Z6925,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4614 u124 124),(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5361 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5808,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 Z2939 57),(R Z7074 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4749 u124 124)⟩,⟨⟨Z387,(R Z5477 u117 117),Z387,Z387⟩,⟨Z1845,Z6068,Z1845,Z1845⟩,⟨Z3353,(R Z7613 u83 83),Z3353,Z3353⟩,Z4922⟩,⟨⟨(R u46 Z659 46),(R (R Z5579 u93 93) u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6476,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3594,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z5679 u127 127),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2497 108),(R (R Z6801 u68 68) u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3974,Z5252⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5394 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z1663 1),(R (R Z5830 u109 109) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7164,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4811 u124 124)⟩,⟨⟨Z443,(R Z5502 u127 127),Z443,Z443⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6192 u88 88),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3417,(R Z4955 u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z5599 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2233,Z6656,Z2233,Z2233⟩,Z3656,Z5039⟩,⟨⟨(R u57 Z1254 57),Z5699,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6856 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4092 u109 109),(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z5427 u93 93) u117 117),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1724,(R (R Z5859 u117 117) u127 127),Z1724,Z1724⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7231,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4840⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5524 u93 93) u109 109),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6276,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3472,(R Z4974 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5626 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2308,(R Z6740 u68 68),Z2308,Z2308⟩,Z3763,(R Z5207 u127 127)⟩,⟨⟨Z1355,(R (R Z5726 u102 102) u109 109),Z1355,Z1355⟩,⟨(R u116 Z2693 116),Z6894,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4470 u102 102),Z5318⟩⟩,⟨⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z5449,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R Z1790 u3 3),(R (R Z5972 u68 68) u80 80),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z3318,(R (R Z7418 u80 80) u83 83),Z3318,Z3318⟩,(R Z4876 u109 109)⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R (R Z5555 u93 93) u117 117),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨Z2047,(R Z6380 u82 82),Z2047,Z2047⟩,Z3546,(R Z4994 u109 109)⟩,⟨⟨Z1032,(R Z5651 u127 127),Z1032,Z1032⟩,⟨(R Z2423 u15 15),(R Z6771 u68 68),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3858,(R Z5230 u93 93)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R Z5744 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u55 Z2828 55),(R Z6941 u80 80),(R u55 Z2828 55),(R u55 Z2828 55)⟩,Z4654,Z5340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5366 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5817 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2947 57),(R Z7088 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u1 Z396 1),(R Z5482 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u116 Z1850 116),(R Z6112 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3373,(R Z7713 u88 88),Z3373,Z3373⟩,(R Z4929 u109 109)⟩,⟨⟨Z686,(R (R (R Z5583 u93 93) u117 117) u127 127),Z686,Z686⟩,⟨Z2202,(R Z6512 u88 88),Z2202,Z2202⟩,Z3613,(R Z5025 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z5684 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2512 57),(R (R Z6813 u68 68) u83 83),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4002,(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5400,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z1675 1),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z3022 57),(R (R Z7191 u80 80) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4819 u93 93)⟩,⟨⟨(R u106 Z473 106),(R Z5506 u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,Z3427,Z4960⟩,⟨⟨Z774,(R Z5603 u102 102),Z774,Z774⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6714 u68 68),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3672,(R Z5043 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5704 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6864 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z4226,Z5295⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5432 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u106 Z1753 106),(R (R Z5865 u117 117) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z3199 126),Z7258,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4845 u117 117)⟩,⟨⟨Z538,(R Z5529 u93 93),Z538,Z538⟩,⟨(R u71 Z2007 71),(R (R Z6308 u80 80) u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3493,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z881,Z5632,Z881,Z881⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6748 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3783,(R Z5211 u102 102)⟩,⟨⟨(R Z1364 u28 28),(R (R (R Z5730 u102 102) u109 109) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6902 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4524 u102 102) u109 109),Z5324⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5453 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1813,(R (R Z5988 u68 68) u88 88),Z1813,Z1813⟩,⟨Z3322,(R Z7463 u80 80),Z3322,Z3322⟩,(R Z4885 u117 117)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z2077 u102 102),(R (R Z6408 u83 83) u88 88),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3563,(R Z4998 u117 117)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5657 u102 102),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z2449 u109 109),(R (R (R Z6780 u68 68) u80 80) u83 83),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3862,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u126 Z1539 126),(R (R (R Z5748 u102 102) u117 117) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u55 Z2837 55),Z7011,(R u55 Z2837 55),(R u55 Z2837 55)⟩,Z4698,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5370 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1614,(R (R Z5821 u109 109) u124 124),Z1614,Z1614⟩,⟨(R u121 Z2956 121),Z7111,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4787⟩,⟨⟨(R u65 Z415 65),(R Z5490 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6136,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩,(R Z4941 u102 102)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5590 u109 109),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z2210 u44 44),Z6576,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3617,(R Z5031 u109 109)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5688,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2524 57),(R Z6822 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4022,(R (R Z5264 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5409,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1695 65),(R Z5839 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3032 57),(R Z7199 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4824 u93 93) u124 124)⟩,⟨⟨(R u106 Z484 106),(R (R Z5510 u93 93) u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1947 u54 54),(R Z6240 u82 82),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3443,(R Z4964 u124 124)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5607 u102 102) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6720 u68 68) u88 88),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3719,(R Z5051 u117 117)⟩,⟨⟨Z1296,(R (R Z5717 u102 102) u109 109),Z1296,Z1296⟩,⟨Z2629,Z6884,Z2629,Z2629⟩,Z4286,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5440,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1767,(R (R Z5869 u117 117) u124 124),Z1767,Z1767⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7273,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R Z4852 u102 102)⟩,⟨⟨Z544,(R (R Z5535 u93 93) u102 102),Z544,Z544⟩,⟨(R u71 Z2018 71),(R Z6332 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3503,Z4984⟩,⟨⟨(R Z885 u20 20),(R Z5639 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6752 u68 68),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3821,(R Z5218 u117 117)⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5734 u102 102) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u55 Z2735 55),Z6909,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4590 u109 109),(R Z5328 u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5458 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1817,(R Z6008 u68 68),Z1817,Z1817⟩,⟨Z3328,(R (R Z7494 u82 82) u83 83),Z3328,Z3328⟩,Z4891⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5568 u93 93) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z2082 u102 102),(R Z6428 u83 83),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3572,(R Z5003 u102 102)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5661 u102 102) u124 124),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6786 u68 68) u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3868,Z5242⟩,⟨⟨(R u126 Z1545 126),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u55 (R Z2849 u23 23) 55),Z7045,(R u55 (R Z2849 u23 23) 55),(R u55 (R Z2849 u23 23) 55)⟩,Z4734,(R Z5351 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5357,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1560,(R Z5803 u117 117),Z1560,Z1560⟩,⟨(R u116 Z2916 116),Z7061,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4746⟩,⟨⟨(R u71 Z332 71),(R (R Z5463 u102 102) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1831,(R Z6048 u82 82),Z1831,Z1831⟩,⟨Z3341,(R Z7605 u83 83),Z3341,Z3341⟩,(R Z4901 u124 124)⟩,⟨⟨Z654,(R (R Z5576 u93 93) u127 127),Z654,Z654⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6464,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3589,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨Z1088,(R Z5676 u117 117),Z1088,Z1088⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z6795 u68 68) u82 82) u88 88),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3883,Z5249⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5390 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1639 92),(R (R Z5827 u109 109) u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2961 121),Z7149,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4802 u102 102)⟩,⟨⟨(R u65 Z431 65),Z5496,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1893 u5 5),(R Z6180 u82 82),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z3390,(R Z4952 u93 93)⟩,⟨⟨(R u71 Z746 71),Z5595,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z2222 108),Z6632,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3649,Z5036⟩,⟨⟨(R u57 Z1242 57),(R Z5696 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2556 u117 117),(R Z6848 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4046 u127 127),(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z5420 u93 93) u102 102),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1712,(R (R Z5852 u124 124) u127 127),Z1712,Z1712⟩,⟨(R u121 Z3060 121),(R Z7220 u83 83),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4834 u117 117)⟩,⟨⟨Z496,(R (R Z5520 u93 93) u127 127),Z496,Z496⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6264,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,Z3469,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z5623 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u46 Z2299 46),(R (R Z6734 u68 68) u82 82),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3754,(R Z5197 u102 102)⟩,⟨⟨(R u92 Z1326 92),(R (R Z5723 u102 102) u124 124),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u116 Z2642 116),(R Z6890 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4426 u102 102),(R (R Z5312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5446 u109 109),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1779,(R Z5960 u68 68),Z1779,Z1779⟩,⟨(R u126 Z3306 126),(R (R Z7406 u80 80) u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4857 u102 102) u124 124)⟩,⟨⟨Z557,(R (R (R Z5540 u93 93) u102 102) u124 124),Z557,Z557⟩,⟨Z2041,(R Z6368 u82 82),Z2041,Z2041⟩,Z3522,(R Z4990 u127 127)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5647 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2409,(R Z6759 u68 68),Z2409,Z2409⟩,Z3833,(R Z5226 u93 93)⟩,⟨⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5741 u102 102) u124 124),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6927,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4630 u109 109),(R Z5335 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5362 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1600 u93 93),(R Z5810 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2941 57),(R Z7075 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4768⟩,⟨⟨(R u1 Z389 1),Z5478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u108 Z1846 108),Z6076,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3355,Z7662,Z3355,Z3355⟩,Z4925⟩,⟨⟨Z663,(R (R Z5580 u93 93) u127 127),Z663,Z663⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6484,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3596,Z5022⟩,⟨⟨(R Z1126 u88 88),(R Z5680 u109 109),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z6807 u68 68) u83 83) u88 88),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3982,Z5253⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5395 u109 109) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z1666 1),(R (R Z5831 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3019 57),Z7183,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4812 u127 127)⟩,⟨⟨Z452,(R Z5503 u117 117),Z452,Z452⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6200,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3422,Z4957⟩,⟨⟨(R Z754 u80 80),(R (R Z5600 u102 102) u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,Z3658,(R Z5040 u124 124)⟩,⟨⟨(R u121 Z1265 121),(R Z5701 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6858 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4094,(R Z5289 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5428 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1728,(R (R Z5862 u124 124) u127 127),Z1728,Z1728⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7241 u88 88),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4841 u109 109)⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5525 u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u7 Z1995 7),Z6284,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3488,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5628 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2310,(R Z6741 u68 68),Z2310,Z2310⟩,Z3775,(R Z5208 u93 93)⟩,⟨⟨Z1358,(R (R Z5727 u102 102) u109 109),Z1358,Z1358⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6895,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4482 u109 109),Z5320⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5450 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1791 u3 3),(R (R Z5976 u68 68) u82 82),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z3319,(R Z7427 u80 80),Z3319,Z3319⟩,(R Z4880 u109 109)⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R (R Z5559 u93 93) u109 109),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R Z2054 u8 8),(R Z6384 u82 82),(R Z2054 u8 8),(R Z2054 u8 8)⟩,Z3547,Z4995⟩,⟨⟨Z1041,(R (R Z5652 u124 124) u127 127),Z1041,Z1041⟩,⟨(R Z2425 u15 15),(R Z6772 u68 68),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3859,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R Z5745 u102 102) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u55 Z2830 55),(R Z6954 u82 82),(R u55 Z2830 55),(R u55 Z2830 55)⟩,Z4662,(R Z5341 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5367 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1604 u127 127),(R Z5818 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7090 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4782 u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z5487 u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6120 u83 83),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩,Z4932⟩,⟨⟨Z695,(R (R Z5585 u93 93) u127 127),Z695,Z695⟩,⟨Z2204,(R Z6516 u88 88),Z2204,Z2204⟩,Z3614,Z5026⟩,⟨⟨Z1197,(R (R Z5685 u109 109) u124 124),Z1197,Z1197⟩,⟨(R u57 Z2515 57),(R (R Z6815 u68 68) u83 83),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4006 u102 102),(R (R Z5260 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5402 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z1689 65),(R (R Z5835 u109 109) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3029 57),(R Z7194 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4820 u93 93)⟩,⟨⟨(R u106 Z476 106),(R Z5507 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u46 Z1926 46),Z6216,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3428,Z4961⟩,⟨⟨Z777,(R (R Z5604 u102 102) u117 117),Z777,Z777⟩,⟨(R u108 Z2273 108),(R (R Z6716 u68 68) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3689,(R Z5045 u124 124)⟩,⟨⟨(R u121 Z1277 121),(R Z5705 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2613,(R Z6866 u68 68),Z2613,Z2613⟩,Z4236,(R Z5296 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5435 u109 109),Z247,Z247⟩,⟨(R u106 Z1758 106),(R Z5866 u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z3201 126),Z7265,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4847 u124 124)⟩,⟨⟨Z540,(R (R Z5530 u93 93) u124 124),Z540,Z540⟩,⟨(R u71 Z2010 71),(R Z6316 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3498,Z4979⟩,⟨⟨Z882,(R Z5634 u117 117),Z882,Z882⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6749 u68 68) u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3789,Z5213⟩,⟨⟨(R Z1365 u28 28),(R (R (R Z5731 u102 102) u109 109) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6903 u82 82),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4526 u102 102),(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5455 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1814,(R Z5996 u68 68),Z1814,Z1814⟩,⟨Z3323,(R Z7465 u80 80),Z3323,Z3323⟩,(R Z4887 u124 124)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5563 u93 93) u109 109),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z2078 u102 102),(R Z6416 u83 83),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3564,Z4999⟩,⟨⟨(R Z1072 u117 117),(R Z5658 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z6782 u68 68) u80 80) u88 88),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3863,(R Z5236 u102 102)⟩,⟨⟨(R u126 Z1541 126),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u55 Z2839 55),Z7019,(R u55 Z2839 55),(R u55 Z2839 55)⟩,(R Z4702 u124 124),(R Z5348 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5371 u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5822 u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2957 121),(R Z7123 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4788 u102 102)⟩,⟨⟨(R u65 Z418 65),(R Z5492 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1871,Z6144,Z1871,Z1871⟩,⟨Z3384,Z7800,Z3384,Z3384⟩,(R Z4944 u109 109)⟩,⟨⟨(R Z703 u110 110),Z5591,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z2212 u44 44),Z6580,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3619,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R Z5689 u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u121 Z2541 121),(R Z6826 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4026,(R (R Z5266 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5411 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1698 65),(R Z5841 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3033 57),(R Z7203 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u106 Z485 106),(R (R Z5513 u93 93) u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1977,(R Z6244 u83 83),Z1977,Z1977⟩,Z3445,(R Z4965 u127 127)⟩,⟨⟨Z811,Z5619,Z811,Z811⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6723 u68 68),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3722,(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5718 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u55 Z2631 55),Z6885,(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z4342,(R Z5303 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5441 u124 124),Z287,Z287⟩,⟨Z1768,(R (R Z5870 u117 117) u127 127),Z1768,Z1768⟩,⟨(R u55 Z3231 55),Z7275,(R u55 Z3231 55),(R u55 Z3231 55)⟩,(R Z4853 u102 102)⟩,⟨⟨Z546,(R (R Z5536 u93 93) u102 102),Z546,Z546⟩,⟨(R u71 Z2021 71),(R Z6340 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505,Z4985⟩,⟨⟨(R Z887 u20 20),Z5640,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2401,(R (R Z6753 u68 68) u88 88),Z2401,Z2401⟩,Z3823,(R Z5221 u127 127)⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),(R Z5735 u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6910,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4594,(R (R Z5329 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5459 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1818,(R Z6012 u68 68),Z1818,Z1818⟩,⟨Z3333,(R Z7539 u82 82),Z3333,Z3333⟩,(R Z4894 u117 117)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5570 u93 93) u124 124),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z2083,(R Z6432 u83 83),Z2083,Z2083⟩,Z3574,(R (R Z5004 u102 102) u109 109)⟩,⟨⟨Z1076,(R (R Z5662 u102 102) u127 127),Z1076,Z1076⟩,⟨Z2454,(R (R Z6787 u68 68) u80 80),Z2454,Z2454⟩,Z3875,(R Z5243 u117 117)⟩,⟨⟨(R u126 Z1546 126),(R (R Z5794 u109 109) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u55 (R Z2850 u23 23) 55),Z7046,(R u55 (R Z2850 u23 23) 55),(R u55 (R Z2850 u23 23) 55)⟩,Z4739,(R Z5352 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5358,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1566,Z5804,Z1566,Z1566⟩,⟨(R u116 Z2921 116),Z7063,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u71 Z333 71),Z5475,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6052 u83 83),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3351,(R Z7607 u83 83),Z3351,Z3351⟩,(R Z4902 u127 127)⟩,⟨⟨(R u46 Z656 46),(R (R Z5577 u93 93) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6468,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3591,(R Z5009 u102 102)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5677,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2485 108),(R (R Z6798 u68 68) u82 82),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3885,(R Z5250 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5391 u109 109),Z35,Z35⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5828 u109 109) u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4807⟩,⟨⟨Z436,(R Z5498 u127 127),Z436,Z436⟩,⟨(R Z1897 u5 5),(R Z6184 u83 83),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3413,Z4953⟩,⟨⟨(R u71 Z748 71),(R Z5596 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 Z2224 108),Z6636,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3651,Z5037⟩,⟨⟨(R u57 Z1245 57),(R Z5697 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2560,(R Z6849 u68 68),Z2560,Z2560⟩,Z4064,(R Z5285 u109 109)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z5423 u93 93) u109 109),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1715,Z5854,Z1715,Z1715⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7222 u83 83),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4836 u124 124)⟩,⟨⟨Z503,(R (R Z5521 u93 93) u102 102),Z503,Z503⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3470,(R Z4972 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5624 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u46 Z2302 46),(R (R Z6735 u68 68) u83 83),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3756,Z5199⟩,⟨⟨(R (R Z1339 u82 82) u122 122),(R (R Z5724 u102 102) u127 127),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u116 Z2647 116),Z6892,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4442,Z5315⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5447,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1787 u3 3),(R Z5964 u68 68),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7415 u80 80) u83 83),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z2042,(R Z6372 u82 82),Z2042,Z2042⟩,Z3524,(R Z4991 u102 102)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5648 u117 117) u124 124),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2413,(R Z6761 u68 68),Z2413,Z2413⟩,Z3835,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R (R u92 Z1443 92) u124 124),(R (R Z5742 u102 102) u127 127),(R (R u92 Z1443 92) u124 124),(R (R u92 Z1443 92) u124 124)⟩,⟨(R u55 Z2826 55),(R Z6937 u80 80),(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R (R Z4634 u109 109) u117 117),(R Z5337 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5364 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5814 u124 124),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2945 57),(R Z7077 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4772⟩,⟨⟨(R u1 Z392 1),(R Z5480 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u116 Z1847 116),Z6104,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3357,(R Z7705 u88 88),Z3357,Z3357⟩,(R Z4926 u102 102)⟩,⟨⟨Z683,(R (R Z5581 u93 93) u117 117),Z683,Z683⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6500 u88 88),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3609,Z5023⟩,⟨⟨(R Z1127 u82 82),(R Z5681 u109 109),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2507,(R (R Z6810 u68 68) u83 83),Z2507,Z2507⟩,Z3986,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5396 u109 109) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z1672 1),(R (R Z5832 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3020 57),(R (R Z7188 u80 80) u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4814 u93 93)⟩,⟨⟨(R Z462 u42 42),(R (R Z5504 u117 117) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6204,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3424,(R Z4958 u109 109)⟩,⟨⟨Z770,(R Z5601 u102 102),Z770,Z770⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6680,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3663,(R Z5041 u127 127)⟩,⟨⟨(R u121 Z1270 121),(R Z5702 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6860 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4210 u102 102),(R (R Z5291 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5429 u93 93) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u106 Z1740 106),(R Z5863 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z3195 126),(R Z7243 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4843⟩,⟨⟨Z523,(R Z5526 u93 93),Z523,Z523⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z6300 u80 80) u83 83),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3489,(R Z4976 u93 93)⟩,⟨⟨Z871,(R Z5629 u109 109),Z871,Z871⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6743 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3776,Z5209⟩,⟨⟨Z1361,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1361,Z1361⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6896,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4486,Z5322⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5451,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1799,(R (R Z5980 u68 68) u83 83),Z1799,Z1799⟩,⟨Z3320,(R (R Z7437 u80 80) u88 88),Z3320,Z3320⟩,(R (R Z4881 u109 109) u124 124)⟩,⟨⟨Z599,(R (R Z5560 u93 93) u109 109),Z599,Z599⟩,⟨(R Z2055 u8 8),(R Z6392 u82 82),(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3548,Z4996⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5654 u102 102),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z2427 u15 15),(R Z6774 u68 68),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3860,(R Z5232 u93 93)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R (R Z5746 u102 102) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u55 Z2833 55),(R Z6964 u83 83),(R u55 Z2833 55),(R u55 Z2833 55)⟩,(R Z4666 u124 124),Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5368 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2954 121),(R Z7100 u83 83),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u1 Z401 1),Z5488,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u116 Z1856 116),Z6124,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩,Z4934⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z2207,(R Z6524 u88 88),Z2207,Z2207⟩,Z3615,(R Z5028 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5686 u109 109) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2516 57),(R (R Z6818 u68 68) u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4014,(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5403,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z1692 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3030 57),(R Z7195 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u106 Z479 106),(R (R Z5508 u124 124) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u46 Z1929 46),Z6224,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3437,(R Z4962 u117 117)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5605 u102 102),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u108 Z2275 108),(R (R Z6717 u68 68) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3696,(R Z5046 u127 127)⟩,⟨⟨(R Z1282 u93 93),(R Z5706 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u55 Z2625 55),(R Z6869 u68 68),(R u55 Z2625 55),(R u55 Z2625 55)⟩,(R Z4240 u117 117),(R Z5297 u127 127)⟩⟩,⟨⟨⟨Z267,Z5437,Z267,Z267⟩,⟨(R Z1761 u102 102),(R Z5867 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z3203 126),Z7267,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4848 u127 127)⟩,⟨⟨Z541,(R (R Z5531 u93 93) u127 127),Z541,Z541⟩,⟨(R u71 Z2012 71),(R Z6324 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3500,(R Z4980 u102 102)⟩,⟨⟨Z883,(R Z5636 u124 124),Z883,Z883⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6750 u68 68) u82 82),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3803,Z5215⟩,⟨⟨(R u92 Z1373 92),(R Z5732 u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6905,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4542 u102 102),(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5456 u102 102) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1815,(R Z6000 u68 68),Z1815,Z1815⟩,⟨Z3325,(R Z7469 u80 80),Z3325,Z3325⟩,Z4889⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z2079 u102 102),(R Z6420 u83 83),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3566,(R Z5000 u124 124)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5659 u102 102) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6784 u68 68) u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3864,(R Z5239 u109 109)⟩,⟨⟨(R u126 Z1542 126),(R (R Z5750 u102 102) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u55 Z2842 55),Z7028,(R u55 Z2842 55),(R u55 Z2842 55)⟩,(R (R Z4718 u117 117) u127 127),Z5349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5372 u102 102) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5824 u109 109) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2958 121),Z7138,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4794⟩,⟨⟨(R u65 Z424 65),(R Z5493 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨Z3385,Z7824,Z3385,Z3385⟩,Z4945⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5592,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z2213 u44 44),Z6584,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3620,(R Z5033 u109 109)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5691 u124 124),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u121 Z2542 121),(R (R Z6831 u68 68) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4030,(R (R Z5267 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5414 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1700 65),(R Z5842 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3034 57),(R (R Z7204 u82 82) u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4826⟩,⟨⟨(R u106 Z486 106),(R Z5515 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3446,(R Z4966 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6724 u68 68),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3742,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5719 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u55 Z2632 55),(R Z6886 u80 80),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z4344,(R Z5306 u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5442 u127 127),Z290,Z290⟩,⟨Z1770,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1770,Z1770⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7298 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4854 u102 102)⟩,⟨⟨Z547,(R (R Z5537 u93 93) u102 102),Z547,Z547⟩,⟨(R Z2024 u119 119),(R (R Z6352 u82 82) u83 83),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3517,Z4986⟩,⟨⟨Z932,(R Z5642 u127 127),Z932,Z932⟩,⟨Z2402,(R Z6755 u68 68),Z2402,Z2402⟩,Z3824,(R Z5222 u93 93)⟩,⟨⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5736 u102 102) u124 124),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u126 Z2809 126),Z6912,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4602,(R Z5331 u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5460 u102 102) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1819,(R Z6020 u68 68),Z1819,Z1819⟩,⟨Z3335,(R Z7541 u82 82),Z3335,Z3335⟩,Z4895⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5572 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u57 Z2095 57),(R Z6440 u83 83),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3575,(R Z5005 u102 102)⟩,⟨⟨Z1077,(R Z5672 u109 109),Z1077,Z1077⟩,⟨(R u46 Z2458 46),(R (R Z6788 u68 68) u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3880,Z5244⟩,⟨⟨Z1553,(R (R Z5795 u109 109) u127 127),Z1553,Z1553⟩,⟨Z2878,Z7048,Z2878,Z2878⟩,(R Z4740 u102 102),Z5354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20601 ok20601)
