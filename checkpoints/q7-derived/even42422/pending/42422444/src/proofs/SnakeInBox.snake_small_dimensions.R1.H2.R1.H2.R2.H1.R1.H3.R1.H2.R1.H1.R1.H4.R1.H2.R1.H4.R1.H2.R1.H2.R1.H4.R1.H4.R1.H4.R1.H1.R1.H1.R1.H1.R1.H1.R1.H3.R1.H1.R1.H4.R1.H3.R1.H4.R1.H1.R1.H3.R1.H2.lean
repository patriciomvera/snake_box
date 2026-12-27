import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s17415 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9150621011627589025888) (lf 286739) (lf 286739)) (node (lf 48933166964745) (lf 118759604551706) (lf 48933166964745) (lf 48933166964745)) (lf 3318163) (lf 1144000075715493916)) (node (node (lf 10256777027746147745798) (lf 1103496268921569316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 66526963769431) (lf 114361558089808) (lf 66526963769431) (lf 66526963769431)) (lf 3457357) (lf 9150611975841031946284)) (node (node (lf 1400875) (lf 882786895388639240) (lf 1400875) (lf 1400875)) (lf 1603340847750594628) (lf 3408255) (lf 1116998268757803072)) (node (node (lf 136352328261814) (lf 76970780180492) (lf 136352328261814) (lf 136352328261814)) (lf 2056437) (lf 136347495612440) (lf 1144040757645852744))) (node (node (node (lf 11074117765) (lf 137999849668616) (lf 11074117765) (lf 11074117765)) (node (lf 6376005711) (lf 882795693226885156) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 1144000075715657756)) (node (node (lf 1279072873654419468) (lf 138000118399018) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 136904298930389) (lf 3375457) (lf 954863182198407222)) (node (node (lf 95119232770189) (lf 972867685371379720) (lf 95119232770189) (lf 95119232770189)) (lf 15504007335) (lf 864785690750451736) (lf 1026926274868363328)) (node (node (lf 8523341871) (lf 6125057704176870785044) (lf 8523341871) (lf 8523341871)) (lf 2007253) (lf 126450951569432) (lf 8486511196778003169364))) (node (node (node (lf 614411) (lf 134702523580428) (lf 614411) (lf 614411)) (node (lf 14295916691) (lf 972878685722574886) (lf 14295916691) (lf 14295916691)) (lf 3309867) (lf 864785693569187884)) (node (node (lf 12013854883) (lf 16443179102) (lf 12013854883) (lf 12013854883)) (lf 6241869853) (lf 3391851) (lf 100061598629942)) (node (node (lf 7449468971) (lf 114361557975048) (lf 7449468971) (lf 7449468971)) (lf 13355929156955920744490) (lf 1144014369366392856) (lf 116554004594760)) (node (node (lf 13356277955) (lf 101165002637332) (lf 13356277955) (lf 13356277955)) (lf 17114783927) (lf 819740900128636956) (lf 139646433181782))) (node (node (node (lf 12013707411) (lf 138000118136858) (lf 12013707411) (lf 12013707411)) (node (lf 9003002018649834406036) (lf 118759604551742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522875) (lf 1026915279752052780)) (node (node (lf 125355869642884) (lf 138004682096714) (lf 125355869642884) (lf 125355869642884)) (lf 1843297) (lf 3424633) (lf 8486529194683838267446)) (node (node (lf 20669825044) (lf 118753564753928) (lf 20669825044) (lf 20669825044)) (lf 110621361574202983892762670) (lf 126450682888216) (lf 125351037190216)) (node (node (lf 1026937276495052932) (lf 891803990382395414) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007229) (lf 1026906483658915868) (lf 1117015860944044122)))) (node (node (node (node (lf 1335429) (lf 9371981942711529554020) (lf 1335429) (lf 1335429)) (node (lf 48933703852041) (lf 7969759141945038684196) (lf 48933703852041) (lf 48933703852041)) (lf 3383707) (lf 85769021243420)) (node (node (lf 48929945346057) (lf 134702523793446) (lf 48929945346057) (lf 48929945346057)) (node (lf 66526426882073) (lf 936857579513495614) (lf 66526426882073) (lf 66526426882073)) (lf 3473749) (lf 1116987273641803820)) (node (node (lf 11544125602) (lf 96760244649992) (lf 11544125602) (lf 11544125602)) (lf 1603340847750348836) (lf 864791188308672523) (lf 8412670166292385923136)) (node (node (lf 4228210715) (lf 7969741114352389636108) (lf 4228210715) (lf 4228210715)) (lf 2023651) (lf 126450683035672) (lf 116554273046612))) (node (node (node (lf 13221798021) (lf 16443179016) (lf 13221798021) (lf 13221798021)) (node (lf 7449731147) (lf 972867685371691044) (lf 7449731147) (lf 7449731147)) (lf 3326231) (lf 7822239236948668891180)) (node (node (lf 14832345229) (lf 138000520953904) (lf 14832345229) (lf 14832345229)) (lf 16644833497) (lf 3514795) (lf 1026920777310076982)) (node (node (lf 103915460010125) (lf 882796790993436680) (lf 103915460010125) (lf 103915460010125)) (lf 131407143297191) (lf 1026915279751708696) (lf 1144019866924826688)) (node (node (lf 21475369022) (lf 7969732111551181389844) (lf 21475369022) (lf 21475369022)) (lf 8121147479) (lf 139646433312792) (lf 8486529211176512684116))) (node (node (node (lf 94568470126724) (lf 16844537878) (lf 94568470126724) (lf 94568470126724)) (node (lf 12544200349672429731908) (lf 7674737338654227218470) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3309873) (lf 94564040376364)) (node (node (lf 303139) (lf 138002668585022) (lf 303139) (lf 303139)) (lf 761941) (lf 3309935) (lf 100062672371766)) (node (node (lf 3288719405) (lf 114354578505736) (lf 3288719405) (lf 3288719405)) (lf 893035) (lf 105559156588568) (lf 1035944469373550664)) (node (node (lf 15235342531) (lf 7674728321559367811092) (lf 15235342531) (lf 15235342531)) (lf 206716307161176) (lf 819740901202378780) (lf 1035953265466703958))) (node (node (node (lf 46731190542357) (lf 16844832794) (lf 46731190542357) (lf 46731190542357)) (node (lf 52232775720983) (lf 972885284000301124) (lf 52232775720983) (lf 52232775720983)) (lf 3408193) (lf 1008900880974168108)) (node (node (lf 12215181474) (lf 765688905285599240) (lf 12215181474) (lf 12215181474)) (lf 1585320401323098192) (lf 3539321) (lf 9150620988537844842550)) (node (node (lf 1396180759832092694) (lf 6124985642184786214924) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 1958097) (lf 116554004594712) (lf 139646433181768)) (node (node (lf 98530627489893313900199942) (lf 972874282441244694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1126034063100707004) (lf 1144000075715379228) (lf 1144039658134208602)))) (node (node (node (node (lf 1597603) (lf 1117019159479009382) (lf 1597603) (lf 1597603)) (node (lf 7181393995) (lf 7969786163542802956324) (lf 7181393995) (lf 7181393995)) (lf 3293453) (lf 9150593952646429409308)) (node (node (lf 1261056275853246472) (lf 1103496269055787046) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 66526426865737) (lf 7969885260326791331908) (lf 66526426865737) (lf 66526426865737)) (lf 3342681) (lf 864791189785149494)) (node (node (lf 26941055131661) (lf 12348243976) (lf 26941055131661) (lf 26941055131661)) (lf 15906676901) (lf 954848888546885656) (lf 105559156768832)) (node (node (lf 12953559213) (lf 882806691430170636) (lf 12953559213) (lf 12953559213)) (lf 2056403) (lf 1026943867054456856) (lf 1117009263874195540))) (node (node (node (lf 319495) (lf 138001997414408) (lf 319495) (lf 319495)) (node (lf 1712209) (lf 828759099599880230) (lf 1712209) (lf 1712209)) (lf 3440925) (lf 8412535047308448284716)) (node (node (lf 1843393) (lf 138000521216048) (lf 1843393) (lf 1843393)) (lf 52232909840411) (lf 3457381) (lf 954863182332723254)) (node (node (lf 8707655931444491223180) (lf 792726996127137800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2040037) (lf 864791188308672536) (lf 9150611986836148224064)) (node (node (lf 12953559217) (lf 7969741118750436147220) (lf 12953559217) (lf 12953559217)) (lf 8523800631) (lf 8264916049926136627228) (lf 9150621005030519259220))) (node (node (node (lf 94568470126724) (lf 138000520839190) (lf 94568470126724) (lf 94568470126724)) (node (lf 12544200349672429617172) (lf 7969786166841337839658) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3473717) (lf 94565114118188)) (node (node (lf 827429) (lf 1103490773510832196) (lf 827429) (lf 827429)) (lf 15101304989) (lf 3391859) (lf 1026920777310224438)) (node (node (lf 12953460909) (lf 936856480001851400) (lf 12953460909) (lf 12953460909)) (lf 892973) (lf 105560230330392) (lf 6040502344)) (node (node (lf 55531042054213) (lf 747687700647411734) (lf 55531042054213) (lf 55531042054213)) (lf 16711884985) (lf 864776896402423836) (lf 126450951569494))) (node (node (node (lf 85771907383428) (lf 138003205521434) (lf 85771907383428) (lf 85771907383428)) (node (lf 65427317907479) (lf 972886383511928902) (lf 65427317907479) (lf 65427317907479)) (lf 3162439) (lf 1144008871808548908)) (node (node (lf 126456052375714) (lf 76970780098568) (lf 126456052375714) (lf 126456052375714)) (lf 123709823844560) (lf 3391869) (lf 9372062982216054931510)) (node (node (lf 1107986675685277862) (lf 7231790286609372577804) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1941681) (lf 1035944469373550616) (lf 1117015860944044104)) (node (node (lf 15436669122) (lf 107757106135062) (lf 15436669122) (lf 15436669122)) (lf 1720444884563640414) (lf 954848890023739420) (lf 136347495776346)))) (node (node (node (node (lf 4630585349) (lf 16844505096) (lf 4630585349) (lf 4630585349)) (node (lf 7315480645) (lf 936849888569327652) (lf 7315480645) (lf 7315480645)) (lf 3260687) (lf 9371972895929856196636)) (node (node (lf 15944730714125) (lf 134702523826218) (lf 15944730714125) (lf 15944730714125)) (node (lf 53332287234073) (lf 972886377472131142) (lf 53332287234073) (lf 53332287234073)) (lf 3473755) (lf 8486367065097252634678)) (node (node (lf 11068532859376786292772) (lf 90164114522120) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 61029808136231) (lf 1035913683047514136) (lf 105560230510656)) (node (node (lf 4362592311) (lf 972878683977744396) (lf 4362592311) (lf 4362592311)) (lf 1728691) (lf 1035953265466703896) (lf 1035944469373599828))) (node (node (node (lf 79791760533807327459983364) (lf 138003205521416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 5839167571) (lf 882806693175001126) (lf 5839167571) (lf 5839167571)) (lf 3424553) (lf 864785692227010604)) (node (node (lf 2886000675) (lf 134703463465030) (lf 2886000675) (lf 2886000675)) (lf 1810525) (lf 3408231) (lf 8486457137089800208438)) (node (node (lf 3288719403) (lf 972874282441244680) (lf 3288719403) (lf 3288719403)) (lf 61030076604459) (lf 1008906378532012056) (lf 9371981922920320254016)) (node (node (lf 5570601027) (lf 882806691967041556) (lf 5570601027) (lf 5570601027)) (lf 17114800375) (lf 7084369465202851627036) (lf 125351037190230))) (node (node (node (lf 5435957257) (lf 16845094934) (lf 5435957257) (lf 5435957257)) (node (lf 121510599237781) (lf 7969876242132420296752) (lf 121510599237781) (lf 121510599237781)) (lf 3408183) (lf 8412670155297269645356)) (node (node (lf 94569074278532) (lf 1130517868967493702) (lf 94569074278532) (lf 94569074278532)) (lf 69825498701911) (lf 3539315) (lf 8486511180285328752694)) (node (node (lf 100067571941522) (lf 108857959956488) (lf 100067571941522) (lf 100067571941522)) (lf 1957999) (lf 5771952152) (lf 7114244168)) (node (node (lf 125358554259650) (lf 972867685371379734) (lf 125358554259650) (lf 125358554259650)) (lf 25502253148) (lf 954848888547246108) (lf 139646433312854))) (node (node (node (lf 954848892909928580) (lf 134702523777060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48934106603593) (lf 118759604551754) (lf 48934106603593) (lf 48934106603593)) (lf 3408201) (lf 9150593961442522431532)) (node (node (lf 3288637449) (lf 747678904554258440) (lf 3288637449) (lf 3288637449)) (lf 7181492323) (lf 3506557) (lf 1008911876090298432)) (node (node (lf 135252212596902) (lf 666609716973174796) (lf 135252212596902) (lf 135252212596902)) (lf 974931) (lf 6040502296) (lf 1117018059967332424)) (node (node (lf 48933166964805) (lf 101166210138138) (lf 48933166964805) (lf 48933166964805)) (lf 140204511772910) (lf 1008892084881113116) (lf 1026943867457142880))))) (node (node (node (node (node (lf 548899) (lf 9371981940512506298464) (lf 548899) (lf 548899)) (node (lf 48933703852101) (lf 828753601907441700) (lf 48933703852101) (lf 48933703852101)) (lf 3449251) (lf 1008892084881145884)) (node (node (lf 10256777044238822162438) (lf 137999715909668) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 53332287348761) (lf 118759604600920) (lf 53332287348761) (lf 53332287348761)) (lf 3375445) (lf 9371972904725949218860)) (node (node (lf 7181017131) (lf 972858889278226440) (lf 7181017131) (lf 7181017131)) (lf 1603340847750594596) (lf 3441023) (lf 1144019866924679232)) (node (node (lf 16644513974) (lf 936825693675896844) (lf 16644513974) (lf 16644513974)) (lf 2007267) (lf 139646433148952) (lf 136347495776328))) (node (node (node (lf 13221601413) (lf 138000118136840) (lf 13221601413) (lf 13221601413)) (node (lf 7449747535) (lf 7674737337554715590692) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 9372062967922403770396)) (node (node (lf 10537312397) (lf 1130517867088445482) (lf 10537312397) (lf 10537312397)) (lf 136354476007636) (lf 3408225) (lf 100061330079798)) (node (node (lf 103915728511141) (lf 90166262005768) (lf 103915728511141) (lf 103915728511141)) (lf 16040911047) (lf 94562832187416) (lf 1035933474257322048)) (node (node (lf 11732696719620923899950) (lf 6493992585651732906004) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 2023543) (lf 1117019159478976536) (lf 1008922871877861460))) (node (node (node (lf 1155085) (lf 137998105034764) (lf 1155085) (lf 1155085)) (node (lf 116562394103954) (lf 101166210596902) (lf 116562394103954) (lf 116562394103954)) (lf 3440941) (lf 9150449846254446313516)) (node (node (lf 15235080355) (lf 134706147819630) (lf 15235080355) (lf 15235080355)) (lf 6510321749) (lf 3441003) (lf 1008906378532274230)) (node (node (lf 4228243495) (lf 118759604551688) (lf 4228243495) (lf 4228243495)) (lf 13355938164155175485482) (lf 105557948629016) (lf 116554273030216)) (node (node (lf 14161584323) (lf 1071957876316946452) (lf 14161584323) (lf 14161584323)) (lf 2039929) (lf 8264961085922410414108) (lf 1026943867054456918))) (node (node (node (lf 14161191059) (lf 138000520839194) (lf 14161191059) (lf 14161191059)) (node (lf 9002984002601856041108) (lf 891820490707484740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244351) (lf 1035922479141011500)) (node (node (lf 1368103) (lf 138004682096734) (lf 1368103) (lf 1368103)) (lf 53332690018385) (lf 3449251) (lf 1026920777712959542)) (node (node (lf 1499191) (lf 1071975465952673800) (lf 1499191) (lf 1499191)) (lf 17114718439) (lf 7114129432) (lf 126450683035720)) (node (node (lf 125358554259588) (lf 91264431472662) (lf 125358554259588) (lf 125358554259588)) (lf 1941725) (lf 1035913683047874588) (lf 1035953265466703962)))) (node (node (node (node (lf 1597573) (lf 1117018059967381604) (lf 1597573) (lf 1597573)) (node (lf 12101460473106039095364) (lf 828759099465662500) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3178761) (lf 1116978477548650524)) (node (node (lf 48929945329673) (lf 138001058676774) (lf 48929945329673) (lf 48929945329673)) (node (lf 53332287332425) (lf 972886377069330494) (lf 53332287332425) (lf 53332287332425)) (lf 3490133) (lf 1144008871808679980)) (node (node (lf 1400994) (lf 12348211208) (lf 1400994) (lf 1400994)) (lf 15369789637) (lf 774704900767711256) (lf 8486457142587358347328)) (node (node (lf 21072691242) (lf 7969759128750899150860) (lf 21072691242) (lf 21072691242)) (lf 2023635) (lf 7114276888) (lf 1008922871206690900))) (node (node (node (lf 882795696851353733) (lf 16845832200) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 6375989319) (lf 7969930278730879074340) (lf 6375989319) (lf 6375989319)) (lf 3408153) (lf 819749695953223724)) (node (node (lf 990895282651824268) (lf 1103489672657010736) (lf 990895282651824268) (lf 990895282651824268)) (lf 136354476007636) (lf 3375461) (lf 1035927976699035702)) (node (node (lf 130303739076749) (lf 891803990382395400) (lf 130303739076749) (lf 130303739076749)) (lf 1892581) (lf 1035922479140667416) (lf 8412724209487914467392)) (node (node (lf 21475369008) (lf 6494001592850987663380) (lf 21475369008) (lf 21475369008)) (lf 8121147447) (lf 1144050653250650136) (lf 1026937270387376212))) (node (node (node (lf 10470137988) (lf 137999715434518) (lf 10470137988) (lf 10470137988)) (node (lf 12544200349672429731860) (lf 7969885243834116915238) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3375413) (lf 1008900880974020652)) (node (node (lf 6778298403) (lf 138003205521470) (lf 6778298403) (lf 6778298403)) (lf 6241820701) (lf 3342703) (lf 1116992771199778870)) (node (node (lf 4362477613) (lf 118753161887752) (lf 4362477613) (lf 4362477613)) (lf 7315742765) (lf 1008911876090232856) (lf 116555346772040)) (node (node (lf 1613893) (lf 7969876226739257507860) (lf 1613893) (lf 1613893)) (lf 25233924184) (lf 9371765730346996776988) (lf 125351439925334))) (node (node (node (lf 5704458261) (lf 138001997414426) (lf 5704458261) (lf 5704458261)) (node (lf 48934106488855) (lf 107764488323140) (lf 48934106488855) (lf 48934106488855)) (lf 3440961) (lf 1026915279752085548)) (node (node (lf 15436406946) (lf 792710503452475400) (lf 15436406946) (lf 15436406946)) (lf 15101305049) (lf 3187075) (lf 9371981917422762115126)) (node (node (lf 1396180759362191382) (lf 6272559594774731063308) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1958065) (lf 116554273030168) (lf 1026943867054456904)) (node (node (lf 98531217821735768226848774) (lf 118759604551702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2089087) (lf 954848888949997596) (lf 126450951569498)))) (node (node (node (node (lf 106663500726404) (lf 9372063008604333998182) (lf 106663500726404) (lf 106663500726404)) (node (lf 99740291233317385788735498) (lf 101166076117028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162383) (lf 9371954881531346681884)) (node (node (lf 6107144219) (lf 1103500667102363686) (lf 6107144219) (lf 6107144219)) (node (lf 48933972287513) (lf 7969930296323065118788) (lf 48933972287513) (lf 48933972287513)) (lf 3359067) (lf 864791190053584950)) (node (node (lf 59926672416811) (lf 765702099425329160) (lf 59926672416811) (lf 59926672416811)) (lf 15369543845) (lf 85767678558232) (lf 1008911876090413120)) (node (node (lf 12953559197) (lf 891813890684928012) (lf 12953559197) (lf 12953559197)) (lf 2056371) (lf 123152416636952) (lf 1144030862041071700))) (node (node (node (lf 581639) (lf 16844931080) (lf 581639) (lf 581639)) (node (lf 6510223433) (lf 7305703377987562766374) (lf 6510223433) (lf 6510223433)) (lf 3490077) (lf 8486322023603420708908)) (node (node (lf 15101075613) (lf 16443179070) (lf 15101075613) (lf 15101075613)) (lf 12765570287955625001034) (lf 3506533) (lf 954863182601158710)) (node (node (lf 8707709976289488486540) (lf 101166881308680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16644882660) (lf 100060390408216) (lf 9371972915721065496640)) (node (node (lf 12953526449) (lf 7674638249566820237332) (lf 12953526449) (lf 12953526449)) (lf 7986798679) (lf 8412490002516081475612) (lf 1117009263874359380))) (node (node (node (lf 9961593105863934033926) (lf 16443179030) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 119311307530437) (lf 972878685991010346) (lf 119311307530437) (lf 119311307530437)) (lf 3506485) (lf 1116987273641525292)) (node (node (lf 6778363941) (lf 1103496271069052996) (lf 6778363941) (lf 6778363941)) (lf 14832803997) (lf 3424627) (lf 1116992771199811638)) (node (node (lf 12886352044) (lf 972885277557686280) (lf 12886352044) (lf 12886352044)) (lf 1941733) (lf 1116998268757737496) (lf 123151745466440)) (node (node (lf 6778691653) (lf 792723697592205334) (lf 6778691653) (lf 6778691653)) (lf 1121531563521802424) (lf 8412580074508629049372) (lf 1117019159478976598))) (node (node (node (lf 954848892909928580) (lf 16845094938) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103367511432038939215151174) (lf 108863999950918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227975) (lf 8412724198492798189612)) (node (node (lf 3288653861) (lf 936825693675814920) (lf 3288653861) (lf 3288653861)) (lf 1859683) (lf 3416479) (lf 954868679756546112)) (node (node (lf 135252279746738) (lf 7305577262904345001996) (lf 135252279746738) (lf 135252279746738)) (lf 1712305) (lf 116555346771992) (lf 1144037459110920264)) (node (node (lf 1884359) (lf 936856480001851414) (lf 1884359) (lf 1884359)) (lf 1720444884563640382) (lf 9150539909450900865052) (lf 139646433312858)))) (node (node (node (node (lf 2483200005) (lf 16844537864) (lf 2483200005) (lf 2483200005)) (node (lf 5033730061) (lf 972878685588357156) (lf 5033730061) (lf 5033730061)) (lf 3293455) (lf 9150620974244193681436)) (node (node (lf 51129237069837) (lf 138001058709546) (lf 51129237069837) (lf 51129237069837)) (node (lf 66526963769369) (lf 972891875030270032) (lf 66526963769369) (lf 66526963769369)) (lf 3490139) (lf 864791191127326774)) (node (node (lf 11068532857727317475340) (lf 882795691481792520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 13208400242012121219142) (lf 1116978477548142616) (lf 1116998268757917760)) (node (node (lf 8523358271) (lf 747678904554274836) (lf 8523358271) (lf 8523358271)) (lf 9224480056518695862450) (lf 125351439925272) (lf 116555346821204))) (node (node (node (lf 106507) (lf 16845094920) (lf 106507) (lf 106507)) (node (lf 6107603027) (lf 891813892429758502) (lf 6107603027) (lf 6107603027)) (lf 3457321) (lf 864785692495446060)) (node (node (lf 11208532131) (lf 16443179082) (lf 11208532131) (lf 11208532131)) (lf 6510321755) (lf 3424615) (lf 954863183674900534)) (node (node (lf 4228259887) (lf 12348538888) (lf 4228259887) (lf 4228259887)) (lf 13355938164705535475786) (lf 1026920777309929496) (lf 1116998268758081600)) (node (node (lf 5033746499) (lf 891813891221798932) (lf 5033746499) (lf 5033746499)) (lf 16712130791) (lf 819740898920677404) (lf 126450683035734))) (node (node (node (lf 1543675923) (lf 138004682096662) (lf 1543675923) (lf 1543675923)) (node (lf 119311307415701) (lf 7969885249331675054128) (lf 119311307415701) (lf 119311307415701)) (lf 3522871) (lf 954857686116761644)) (node (node (lf 125355869642914) (lf 1103500669249847366) (lf 125355869642914) (lf 125355869642914)) (lf 69825364451415) (lf 3252619) (lf 1008906379203444790)) (node (node (lf 2523172) (lf 114354578604040) (lf 2523172) (lf 2523172)) (lf 69826438324327) (lf 6040387608) (lf 136347495612488)) (node (node (lf 116561454579844) (lf 792724797103849494) (lf 116561454579844) (lf 116561454579844)) (lf 2056429) (lf 85767678918684) (lf 1144050653250650198))) (node (node (node (lf 116558702747780) (lf 138001058660388) (lf 116558702747780) (lf 116558702747780)) (node (lf 66526426882133) (lf 12348801098) (lf 66526426882133) (lf 66526426882133)) (lf 3457353) (lf 9371954890327439704108)) (node (node (lf 162730942447652) (lf 792714901499052040) (lf 162730942447652) (lf 162730942447652)) (lf 15369789635) (lf 3539325) (lf 1026926274868215872)) (node (node (lf 136902151184567) (lf 8781316788803793485836) (lf 136902151184567) (lf 136902151184567)) (lf 811091) (lf 123151745466392) (lf 1144039658134208584)) (node (node (lf 40136939708425) (lf 972868784883023898) (lf 40136939708425) (lf 40136939708425)) (lf 17114808566) (lf 1026906483659030556) (lf 9150612004428334268512))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944126048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 44535120437257) (lf 7305658340891777351716) (lf 44535120437257) (lf 44535120437257)) (lf 3514795) (lf 1026906483659063324)) (node (node (lf 13745439023113) (lf 1130496976098770982) (lf 13745439023113) (lf 13745439023113)) (node (lf 66526426882121) (lf 1071975470918910040) (lf 66526426882121) (lf 66526426882121)) (lf 3391829) (lf 9150620983040286703660)) (node (node (lf 90068884478223274941366282) (lf 90162369576968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1603336999258325028) (lf 3539327) (lf 954868679890862144)) (node (node (lf 136352328261814) (lf 7969732107153134878732) (lf 136352328261814) (lf 136352328261814)) (lf 2007219) (lf 123151745499160) (lf 139646433312840))) (node (node (node (lf 11074183301) (lf 134701985955848) (lf 11074183301) (lf 11074183301)) (node (lf 5302214727) (lf 7969885242734605287460) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 7084369473998944649260)) (node (node (lf 12684861589) (lf 138000118562858) (lf 12684861589) (lf 12684861589)) (lf 15034163412) (lf 3440993) (lf 100061598515254)) (node (node (lf 97318390243469) (lf 101166210138120) (lf 97318390243469) (lf 97318390243469)) (lf 16040911015) (lf 954857684640038936) (lf 105560230543424)) (node (node (lf 1581121) (lf 828752501322055700) (lf 1581121) (lf 1581121)) (lf 8523817079) (lf 1144040757645852696) (lf 9150593983432754987092))) (node (node (node (lf 3020136461) (lf 137998641610772) (lf 3020136461) (lf 3020136461)) (node (lf 51133264076821) (lf 7305793449980110340134) (lf 51133264076821) (lf 51133264076821)) (lf 3457325) (lf 954857684640268332)) (node (node (lf 8338730055520019054755) (lf 138001997414462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 794717) (lf 3457387) (lf 1026920777310191670)) (node (node (lf 7449600047) (lf 12348801032) (lf 7449600047) (lf 7449600047)) (lf 1941613) (lf 954868679756480536) (lf 1008922871206674504)) (node (node (lf 15235326147) (lf 7305793440084505690132) (lf 15235326147) (lf 15235326147)) (lf 206716307161176) (lf 8412535038512355262492) (lf 123152416637014))) (node (node (node (lf 1220629) (lf 16443179034) (lf 1220629) (lf 1220629)) (node (lf 9003002017000365523092) (lf 107764488159300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309887) (lf 1116987273641639980)) (node (node (lf 6912663591) (lf 666609712007053320) (lf 6912663591) (lf 6912663591)) (lf 12986944728738600517712) (lf 3473785) (lf 9150611981338590085174)) (node (node (lf 34638307581975) (lf 666609712141336588) (lf 34638307581975) (lf 34638307581975)) (lf 17047609574) (lf 136347495497752) (lf 7114276936)) (node (node (lf 1630279) (lf 936839987327189014) (lf 1630279) (lf 1630279)) (lf 1941693) (lf 85769021095964) (lf 125351439925338)))) (node (node (node (node (lf 1335443) (lf 1144039658134257764) (lf 1335443) (lf 1335443)) (node (lf 12101460469257547055112) (lf 7305703376888051138596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3227913) (lf 1144000075715526684)) (node (node (lf 1261056275853262868) (lf 137999849865254) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 66526963769429) (lf 972891874627551294) (lf 66526963769429) (lf 66526963769429)) (lf 3539285) (lf 9372062976718496792620)) (node (node (lf 1417261) (lf 4160929800) (lf 1417261) (lf 1417261)) (lf 15369789605) (lf 819740897712504856) (lf 954868681233039424)) (node (node (lf 21072691226) (lf 7305703363693911605260) (lf 21072691226) (lf 21072691226)) (lf 2023603) (lf 136347495645208) (lf 1026937269984608340))) (node (node (node (lf 73735) (lf 16844832776) (lf 73735) (lf 73735)) (node (lf 7449731143) (lf 972867685774458916) (lf 7449731143) (lf 7449731143)) (lf 3490073) (lf 819749696221659180)) (node (node (lf 1581213) (lf 1130512369932877872) (lf 1581213) (lf 1581213)) (lf 52233044189259) (lf 3391845) (lf 1116992771199664182)) (node (node (lf 6936768500368374268044) (lf 936839987327189000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16711999717) (lf 94565113888792) (lf 9150593972437638709312)) (node (node (lf 106115557171377) (lf 828753600833699860) (lf 106115557171377) (lf 106115557171377)) (lf 8523800679) (lf 7822194192156302082076) (lf 9150611997831264501844))) (node (node (node (lf 11543879812) (lf 137999849668630) (lf 11543879812) (lf 11543879812)) (node (lf 12544182333624451366932) (lf 7969930279830390702118) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3391797) (lf 1026915279751938092)) (node (node (lf 368677) (lf 16845094974) (lf 368677) (lf 368677)) (lf 761885) (lf 3482023) (lf 1144014369366655030)) (node (node (lf 3288702993) (lf 891820483057057800) (lf 3288702993) (lf 3288702993)) (lf 893029) (lf 1026926274868150296) (lf 1117009263874179144)) (node (node (lf 5704851525) (lf 936830091722833940) (lf 5704851525) (lf 5704851525)) (lf 16712130777) (lf 864776895194464284) (lf 1117018059967332438))) (node (node (node (lf 5704491029) (lf 16844931098) (lf 5704491029) (lf 5704491029)) (node (lf 52232641470487) (lf 108863999787078) (lf 52232641470487) (lf 52232641470487)) (lf 3522881) (lf 94565114265644)) (node (node (lf 126456052375714) (lf 101164465094664) (lf 126456052375714) (lf 126456052375714)) (lf 15101305041) (lf 3219847) (lf 1116992771199942710)) (node (node (lf 101717107957927) (lf 6493920523659648335884) (lf 101717107957927) (lf 101717107957927)) (lf 16040730801) (lf 1008922871206674456) (lf 1035951066443415624)) (node (node (lf 1630402) (lf 12348801046) (lf 1630402) (lf 1630402)) (lf 69826975227999) (lf 8412670146501176623132) (lf 1117019159478976602)))) (node (node (node (node (lf 872488965) (lf 1144050653250650218) (lf 872488965) (lf 872488965)) (node (lf 5436432453) (lf 882806693040783396) (lf 5436432453) (lf 5436432453)) (lf 3211535) (lf 1026906484061798428)) (node (node (lf 10404368996933625331722) (lf 137999850127398) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66526426865689) (lf 7969930297422576746566) (lf 66526426865689) (lf 66526426865689)) (lf 3391835) (lf 8265006136212335362102)) (node (node (lf 24741897609229) (lf 792723697592205320) (lf 24741897609229) (lf 24741897609229)) (lf 9003074083391570215076) (lf 85767946993688) (lf 1026926274868330560)) (node (node (lf 12684992669) (lf 101164465602572) (lf 12684992669) (lf 12684992669)) (lf 1859795) (lf 1117015860944044056) (lf 1008922871206723668))) (node (node (node (lf 1677860873) (lf 138002668584968) (lf 1677860873) (lf 1677860873)) (node (lf 1835217) (lf 7969786164642314584102) (lf 1835217) (lf 1835217)) (lf 3227943) (lf 819749697295401004)) (node (node (lf 15033958556) (lf 16845832254) (lf 15033958556) (lf 15033958556)) (lf 12765570287955625000986) (lf 3539301) (lf 8265096208204882935862)) (node (node (lf 8707709974640019669132) (lf 891809487940616200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 61030211084363) (lf 954863182198259736) (lf 1035933474525855808)) (node (node (lf 106115490054320) (lf 7969786154746709934100) (lf 106115490054320) (lf 106115490054320)) (lf 7986798647) (lf 774704904928591900) (lf 9372062998708729348180))) (node (node (node (lf 1140957193) (lf 16844832790) (lf 1140957193) (lf 1140957193)) (node (lf 117112149942421) (lf 972878686393663536) (lf 117112149942421) (lf 117112149942421)) (lf 3522869) (lf 1144008871808401452)) (node (node (lf 125905692565667) (lf 1103500669115629636) (lf 125905692565667) (lf 125905692565667)) (lf 53332690034775) (lf 3473779) (lf 1144014369366687798)) (node (node (lf 12282388643) (lf 936857579513495560) (lf 12282388643) (lf 12282388643)) (lf 1941677) (lf 1144019866924613656) (lf 125351037157448)) (node (node (lf 125908377182403) (lf 101166075904022) (lf 125908377182403) (lf 125908377182403)) (lf 2089211) (lf 8486367050803601473564) (lf 1144040757645852758))) (node (node (node (lf 116558702747794) (lf 138004682096666) (lf 116558702747794) (lf 116558702747794)) (node (lf 1777753) (lf 1071965575314260038) (lf 1777753) (lf 1777753)) (lf 3260743) (lf 8486511174787770613804)) (node (node (lf 2617548809) (lf 972854491231649800) (lf 2617548809) (lf 2617548809)) (lf 6913040483) (lf 3441021) (lf 105558888218688)) (node (node (lf 1107986675685277862) (lf 666609715630997516) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 130857723101360) (lf 1117009263874179096) (lf 1035953265466703944)) (node (node (lf 15436669122) (lf 114354578604054) (lf 15436669122) (lf 15436669122)) (lf 1720444884563509310) (lf 9371900838335818137628) (lf 1144050653250650202)))) (node (node (node (node (lf 4630683653) (lf 134701180551176) (lf 4630683653) (lf 4630683653)) (node (lf 5436383245) (lf 101166076379172) (lf 5436383245) (lf 5436383245)) (lf 3326223) (lf 9371981903129110954012)) (node (node (lf 1279072873654468628) (lf 138000118300714) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 66526426767385) (lf 3277151) (lf 9150449851752004452406)) (node (node (lf 97318390292645) (lf 891802890870751240) (lf 97318390292645) (lf 97318390292645)) (lf 13208400242012121219110) (lf 1144000075715018776) (lf 1144019866924793920)) (node (node (lf 69823350956087) (lf 101165002047508) (lf 69823350956087) (lf 69823350956087)) (lf 2040053) (lf 1117018059967332376) (lf 1117009263874228308))) (node (node (node (lf 221195) (lf 138004682096648) (lf 221195) (lf 221195)) (node (lf 6107619411) (lf 101166210433062) (lf 6107619411) (lf 6107619411)) (lf 3195179) (lf 8412580083304722071596)) (node (node (lf 11476967587) (lf 134704134553680) (lf 11476967587) (lf 11476967587)) (lf 6241869909) (lf 3457383) (lf 9150539923744552026166)) (node (node (lf 3154468903) (lf 107764488110088) (lf 3154468903) (lf 3154468903)) (lf 13355938164705535475754) (lf 1035927976698888216) (lf 1144019866924957760)) (node (node (lf 5570650179) (lf 936849887495585812) (lf 5570650179) (lf 5570650179)) (lf 16712130743) (lf 7822239228152575868956) (lf 7114276950))) (node (node (node (lf 5570207763) (lf 137999715434522) (lf 5570207763) (lf 5570207763)) (node (lf 121510330671253) (lf 7969930285327948841008) (lf 121510330671253) (lf 121510330671253)) (lf 3359035) (lf 9150539918246993887276)) (node (node (lf 1026915284114751620) (lf 138001997611078) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12913288357932669026382) (lf 3375481) (lf 9150593966940080570422)) (node (node (lf 2523156) (lf 972891874627551240) (lf 2523156) (lf 2523156)) (lf 61030076833871) (lf 123151745351704) (lf 139646433149000)) (node (node (lf 125357547602052) (lf 101166210138134) (lf 125357547602052) (lf 125357547602052)) (lf 2056413) (lf 85767947354140) (lf 1026943867054456922))) (node (node (node (lf 47832447000599) (lf 137999715647524) (lf 47832447000599) (lf 47832447000599)) (node (lf 48934106603545) (lf 130854232637514) (lf 48934106603545) (lf 48934106603545)) (lf 3490121) (lf 8486529189186280128556)) (node (node (lf 162730271342600) (lf 101165002031112) (lf 162730271342600) (lf 162730271342600)) (lf 15369789603) (lf 3359103) (lf 1035933474257174592)) (node (node (lf 12886417590) (lf 747674506507763724) (lf 12886417590) (lf 12886417590)) (lf 203417570787410) (lf 125351037157400) (lf 126450951569480)) (node (node (lf 48933703852103) (lf 108863999754266) (lf 48933703852103) (lf 48933703852103)) (lf 17114808558) (lf 85769021210652) (lf 9371972933313251541088))))) (node (node (node (node (node (lf 1204357) (lf 9372063005305799114848) (lf 1204357) (lf 1204357)) (node (lf 48933166948361) (lf 7969741127546529169444) (lf 48933166948361) (lf 48933166948361)) (lf 3547567) (lf 1035913683048022044)) (node (node (lf 48929945346069) (lf 1130500274633703462) (lf 48929945346069) (lf 48929945346069)) (node (lf 48934106505241) (lf 130854232637534) (lf 48934106505241) (lf 48934106505241)) (lf 3424597) (lf 9371981911925203976236)) (node (node (lf 1409195) (lf 91262015422472) (lf 1409195) (lf 1409195)) (lf 13134568224772871192612) (lf 7113736203) (lf 8265096213702441074752)) (node (node (lf 16644571321) (lf 828753600296828940) (lf 16644571321) (lf 16644571321)) (lf 2056439) (lf 125351037190168) (lf 1144050653250650184))) (node (node (node (lf 13221666949) (lf 138000520839176) (lf 13221666949) (lf 13221666949)) (node (lf 6375989323) (lf 891802892481642532) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 819749695013699628)) (node (node (lf 12684861581) (lf 1130534359763107882) (lf 12684861581) (lf 12684861581)) (lf 16644776148) (lf 3490145) (lf 1008906378532159542)) (node (node (lf 103915728511117) (lf 91263626166280) (lf 103915728511117) (lf 103915728511117)) (lf 15503777959) (lf 94563771711512) (lf 1116998268757950528)) (node (node (lf 175926223028272) (lf 7231862348601457147924) (lf 175926223028272) (lf 175926223028272)) (lf 8121147495) (lf 136347495776280) (lf 9371954912317672259668))) (node (node (node (lf 80999653353768227677749252) (lf 134702523645972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 48933972254741) (lf 7969876236634862157862) (lf 48933972254741) (lf 48933972254741)) (lf 3522861) (lf 94563771940908)) (node (node (lf 1351717) (lf 16844931134) (lf 1351717) (lf 1351717)) (lf 6510321693) (lf 3285391) (lf 1035927976699150390)) (node (node (lf 1450033) (lf 108856349278216) (lf 1450033) (lf 1450033)) (lf 7315742821) (lf 105558888153112) (lf 1026937269984591944)) (node (node (lf 14161600707) (lf 882786895791685652) (lf 14161600707) (lf 14161600707)) (lf 25233924214) (lf 8486322014807327686684) (lf 1117015860944044118))) (node (node (node (lf 1946361877) (lf 16845832218) (lf 1946361877) (lf 1946361877)) (node (lf 9003002018649834291348) (lf 936856486981271620) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3350935) (lf 1144008871808516140)) (node (node (lf 88859811120685952352403462) (lf 738667307118723080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1585320401457348696) (lf 3506553) (lf 9371972910223507357750)) (node (node (lf 1396180759832092710) (lf 666609712409772044) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1958125) (lf 139646433034264) (lf 136347495645256)) (node (node (lf 56630687899719) (lf 972868784883023894) (lf 56630687899719) (lf 56630687899719)) (lf 1810621) (lf 1116978477548503068) (lf 1117018059967332442)))) (node (node (node (node (lf 1597587) (lf 9372063007504822370404) (lf 1597587) (lf 1597587)) (node (lf 12101460473106039078920) (lf 792723699337134116) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3244301) (lf 8412724189696705167388)) (node (node (lf 10330573011789929414664) (lf 137999849963558) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 53332287332377) (lf 7674737355146901635140) (lf 53332287332377) (lf 53332287332377)) (lf 3359063) (lf 864791188845625398)) (node (node (lf 26941055131685) (lf 118753161560072) (lf 26941055131685) (lf 26941055131685)) (lf 15906676933) (lf 85766739034136) (lf 9150539929242110165056)) (node (node (lf 21072527386) (lf 7969786150348663422988) (lf 21072527386) (lf 21072527386)) (lf 2056419) (lf 139646433181720) (lf 116555346788436))) (node (node (node (lf 188423) (lf 138001863180296) (lf 188423) (lf 188423)) (node (lf 7449862223) (lf 8781623046772594769956) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 8264961094718503436332)) (node (node (lf 1843357) (lf 1103500667773452336) (lf 1843357) (lf 1843357)) (lf 52233044189211) (lf 3424613) (lf 1144014369366540342)) (node (node (lf 8707709976289488486564) (lf 972868784883023880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2040039) (lf 1116987273641295896) (lf 1026926275271098432)) (node (node (lf 12953559225) (lf 7305658332095684329492) (lf 12953559225) (lf 12953559225)) (lf 8523800663) (lf 774704903854850076) (lf 9371972926716181774420))) (node (node (node (lf 11544002701) (lf 138000118136854) (lf 11544002701) (lf 11544002701)) (node (lf 12544200348022960848916) (lf 7305703380186586021930) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3424565) (lf 1035922479140896812)) (node (node (lf 6778363941) (lf 138004682096702) (lf 6778363941) (lf 6778363941)) (lf 15101305045) (lf 3359091) (lf 1008906378532306998)) (node (node (lf 11215908654132681342992) (lf 107757106135048) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7315693613) (lf 1035933474257109016) (lf 1144030862041055304)) (node (node (lf 6778593349) (lf 7969930269934786052116) (lf 6778593349) (lf 6778593349)) (lf 16712130745) (lf 864776896133988380) (lf 1144039658134208598))) (node (node (node (lf 83418980732527781374738436) (lf 138002668584986) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 52232641372183) (lf 936857586492899398) (lf 52232641372183) (lf 52232641372183)) (lf 3547567) (lf 1116987273641672748)) (node (node (lf 15436529831) (lf 882782497342062600) (lf 15436529831) (lf 15436529831)) (lf 15101272273) (lf 3375485) (lf 1144014369366818870)) (node (node (lf 101167352135846) (lf 666609714825691148) (lf 101167352135846) (lf 101167352135846)) (lf 1941713) (lf 1026937269984591896) (lf 123152416637000)) (node (node (lf 15436669122) (lf 130854232637462) (lf 15436669122) (lf 15436669122)) (lf 69826438225983) (lf 8486457122796149047324) (lf 1144040757645852762)))) (node (node (node (node (lf 2483101701) (lf 137998104625160) (lf 2483101701) (lf 2483101701)) (node (lf 5436432397) (lf 891813892295540772) (lf 5436432397) (lf 5436432397)) (lf 3244303) (lf 9150611967044938924060)) (node (node (lf 1286173) (lf 1130500274902138922) (lf 1286173) (lf 1286173)) (node (lf 66526963769417) (lf 936857580453101638) (lf 66526963769417) (lf 66526963769417)) (lf 3440987) (lf 8412580088802280210486)) (node (node (lf 26941055082509) (lf 101166075904008) (lf 26941055082509) (lf 26941055082509)) (lf 1892455) (lf 1026906483658555416) (lf 1035933474257289280)) (node (node (lf 105565801250972) (lf 936849886958714892) (lf 105565801250972) (lf 105565801250972)) (lf 1859763) (lf 1144037459110920216) (lf 1026937269984641108))) (node (node (node (lf 4899151881) (lf 134704670638088) (lf 4899151881) (lf 4899151881)) (node (lf 1728595) (lf 101166210334758) (lf 1728595) (lf 1728595)) (lf 3408169) (lf 9150404810258172526636)) (node (node (lf 1335331) (lf 134703329247300) (lf 1335331) (lf 1335331)) (lf 12765561280206010400794) (lf 3359079) (lf 8412670160794827784246)) (node (node (lf 8707709976289488437388) (lf 936845484885409800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 61030076801099) (lf 100061329932312) (lf 9150620994035402981440)) (node (node (lf 4765294659) (lf 101165002375188) (lf 4765294659) (lf 4765294659)) (lf 7986667575) (lf 9150359765465805717532) (lf 123151745499222))) (node (node (node (lf 3288473609) (lf 16844931094) (lf 3288473609) (lf 3288473609)) (node (lf 121510599237829) (lf 7305793455477668479024) (lf 121510599237829) (lf 121510599237829)) (lf 3359031) (lf 954857684774584364)) (node (node (lf 125905692565637) (lf 1103496271203270726) (lf 125905692565637) (lf 125905692565637)) (lf 69825498701915) (lf 3506547) (lf 8412724203990356328502)) (node (node (lf 12282388627) (lf 972886377069330440) (lf 12282388627) (lf 12282388627)) (lf 15906676909) (lf 116553870278680) (lf 126450683002952)) (node (node (lf 125908377182341) (lf 90164919828502) (lf 125908377182341) (lf 125908377182341)) (lf 893021) (lf 864776897476165660) (lf 136347495776342))) (node (node (node (lf 116558232961156) (lf 1130500274499485732) (lf 116558232961156) (lf 116558232961156)) (node (lf 53332287348821) (lf 114361557975114) (lf 53332287348821) (lf 53332287348821)) (lf 3342663) (lf 1008900881645305900)) (node (node (lf 3288653833) (lf 738671705165299720) (lf 3288653833) (lf 3288653833)) (lf 7181475939) (lf 3473789) (lf 105559156654144)) (node (node (lf 135252279746726) (lf 7674512144379207122956) (lf 135252279746726) (lf 135252279746726)) (lf 974947) (lf 1144030862041055256) (lf 125351439925320)) (node (node (lf 44535120453701) (lf 972867685371379738) (lf 44535120453701) (lf 44535120453701)) (lf 140204511772910) (lf 85767947468828) (lf 8486529217773582450784)))) (node (node (node (node (lf 10000375941) (lf 137999715434504) (lf 10000375941) (lf 10000375941)) (node (lf 12249124504285802479684) (lf 972867685371592740) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 3277077) (lf 1116978477548781596)) (node (node (lf 10478164980977407000588) (lf 1130512369530224682) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 103972048137830297584173080) (lf 3318163) (lf 9371810780636921724982)) (node (node (lf 97318390292621) (lf 936838887815544840) (lf 97318390292621) (lf 97318390292621)) (lf 13208400238163494748198) (lf 819749693805658136) (lf 1008911876090445888)) (node (node (lf 8523341879) (lf 81368021385236) (lf 8523341879) (lf 8523341879)) (lf 2007269) (lf 1144039658134208536) (lf 8412724220483030745172))) (node (node (node (lf 352267) (lf 1103472078054785036) (lf 352267) (lf 352267)) (node (lf 14295916739) (lf 936849888703545382) (lf 14295916739) (lf 14295916739)) (lf 3244331) (lf 8486367059599694495788)) (node (node (lf 11476983971) (lf 134704671424600) (lf 11476983971) (lf 11476983971)) (lf 761947) (lf 3359083) (lf 9371900852629469298742)) (node (node (lf 4228243499) (lf 108863999754248) (lf 4228243499) (lf 4228243499)) (lf 13355938164705535279146) (lf 100062672109592) (lf 9372062987713613070400)) (node (node (lf 6644392003) (lf 972878684514615316) (lf 6644392003) (lf 6644392003)) (lf 17114783975) (lf 819740899860201500) (lf 136347495645270))) (node (node (node (lf 1812127763) (lf 137999849668634) (lf 1812127763) (lf 1812127763)) (node (lf 9003002018649834406084) (lf 108863999754302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3391803) (lf 1008900880974135340)) (node (node (lf 125355399856260) (lf 16845094986) (lf 125355399856260) (lf 125355399856260)) (lf 12913288357382577635406) (lf 3408249) (lf 9371954895824997842998)) (node (node (lf 20669825044) (lf 114355518177288) (lf 20669825044) (lf 20669825044)) (lf 13503584176538181550126) (lf 125351037042712) (lf 123151745499208)) (node (node (lf 1026937276495052932) (lf 882796790993436694) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007277) (lf 1008892084880998428) (lf 123152416637018))) (node (node (node (lf 10256632912558071889926) (lf 1103489671851704356) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 53332287348809) (lf 972891881070067792) (lf 53332287348809) (lf 53332287348809)) (lf 3195211) (lf 1026915280154820652)) (node (node (lf 162730942431240) (lf 81368021368840) (lf 162730942431240) (lf 162730942431240)) (lf 1876069) (lf 3383707) (lf 105560230395968)) (node (node (lf 136352328261814) (lf 882782497342144524) (lf 136352328261814) (lf 136352328261814)) (lf 2023669) (lf 7114244120) (lf 1117019159478976584)) (node (node (lf 44535120453641) (lf 114361557975066) (lf 44535120453641) (lf 44535120453641)) (lf 3260675) (lf 1116978477548617756) (lf 1035951066711900256))))))
set_option maxRecDepth 524288 in
private def p17415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf540008189114a0fbc3f982b11141039e57f8b0107aa21a4467889d119a039c42a805300be1054276842f087a11fc46383390562084c0de80950fe6000c0df82cd07da04140898ab4829f104c029413b893e02da09cc13902762272073c227118d02de05b884d01ce213c08580bd01ea212a073c0b7109a039c42d80f706d62142073c0b710b221241ea885705620ce43f983ef10a902de1c98387029e10d405b817902ca050c01680f701ea068c439886710c621740d9840d0a0e14240738860834703d407b81650b960f540c481a308c606cc394869f01260b5c2dc80af0d29118e44d840d10f502de0a788cd10d200f407b80f5116a22a40d980b6886b118c434803d08c606940a788cd01ee03d405bc02d016e22a443e8153081a2c241b58435021a227442188cf027a015411784c089a313cc268837c88c7053c1c9838702f2118c43985cb81ee03d44588883081a062445244639632059423185cb042221b22e5c46307aa066c04985cb015e1b7c16a86cc829f0e4c1c3885f02f2223444a814f10ee0ac444748778332118a0a7c895161e22341c9838702f2217c01e802d10ee2214083810d111e0ac43948151110e015c09d814e8e530f54349819f0e5121de446818910bd02de05b80b9163504e609f8139115121c61ea822504522374471832986520d9226dc145114d127e1ea832506c9119611788e088c70f540cd86d4886b103444e836b119e106e19c88c6834721dc57d889681cf02e407381a303120fbc1b5887481cf0f54231846509b6127c21a841b01ce014c18b822f06ca2382422c84510e9103605e840c908b06244534573817a04ca23bc46708ed132658f845f95e2056a212c1b3030d105e44b81891151103608e81088703024c2c34361805a01540238039081a103a0d0c2d50ff9058e0a581aa8107066c0d3407f89e6117a000c81b10ce01fc1ea800107a2020c3eb80350fb1020e041803707aa21cc3c282db0ec9020e1ea85a90b160b6c43940018002218c07c885d00fe211401280f710be02ec06f8313109221a41ee8381072221c412f808900f615cc0d0857f016609dc2c94001903600045908393070e06cc0b9403582ba115423784e9163d0006591803510d200b458b8153021a21241ea8aff10e62184580813f000221ac137871903361f62000cb2102c621b41138053082a105c20d84ed09b6127c21e847f084a132408280b700060004075821301060c5c19482db06c221d2591c86903430f540d04441838207b2208c441093e1042283c0590a0d2c2609281528a0f0dcc437444d89c211aa21fc19b161101fe03f83d5103621a44248085034316a40cd855080ff206c590886702f601941ea8b230b52141c2d3807f09e6032626f8b1e80ff00b45908163089a117c0ad818d031e032406681a1020a10fc26d8849084a01fa594c3c7164f0f6426f84f309e12c96228843b899a10ea591c08510912c8643488491642206c044886710e20f440c14b2187aa14fc0cf85a8959b2b341734b1f874a0f1a24ac50109e61252201c40305cd138627184e0890b13cc2424b1d89e6117c0c64b1b8216227258cc1a50e792c5e4348393070e05e439ec3d5162e06640cf873c962f0f54377819b0d352c561d782d907e92c4e0cf818c89fb13fc27e8af29623218419c886c906720cc40d4b0f844e223a03fc07f00be016c42244c1820a014c260843c961b03cc07b881e881b136c2064b0b805e014c20080829613056c572818c88bb13fc22e4b0782b62c1657883c6960709a43de4ab586fa0f6455a84ce881310241fa447389b611ca224c22f1149100621284db082d053e029841b029e10042244b01807a00fc430442189d6108257fc0bf02152bf6276842e95f702f4085447189d611c2260c4ed0829038627984c081b7036c00480e091c3089c4704aad955a0f1257cc3ad07e6102627e840909df13bc1ec46678a4e0a14291445b850a199a1fcc36307f1101e203845a95cb2b9422e40c38182030c1cd4ae1858a2b8257bc2c705cd2bd6049809c95e70e941fa4ad995b21172578c4df094b13cc2264403894a100c27083c495df1384201846b034d09ce1d981e704e52bb61de839d02f60f4a06ec0bd00420372575c3b107e9115e27f845695d30b9424284f30945113e22781a9080611aa573c4fd15cb13fc2254ae382ba2af61ec8abd089d2b8611982e495bf01f40b44add81ca059a269c4d306f910c6218848789c6121a56dc3d507720fe2216c45301221016202842c921f00dc143890e892713fc2494ad989fe1372247c4ff091d2b5e2188ad589c6113a569c36707d12b460c983e8959f0f141728acd89c2138c2524acb84f208e41244ac9800e003c0ed4ac780e2003406f4ac587aa2b0e0c883e8884f131c2134ac186122afe1ec84af157b138c27a4abb873a0ee41e94ab985da0fa2419c833056220ea0f7c1c103dd2ade1ec81a709e213cc2344ab589fe13ba559c3c706062ac626f84ad89e612b2557c11907b2111426684f6856f0afc10882b6955b1374555c4ff09f92aa61d4828907912a9e1d583c8848308fc1208012954b06640c540f1817e03c2551c2bb05aa08f41594a9d84fe08cc54e47138e260a0414286f88e271bd414b871295432a8435182970d852a8614082850d4d2a7e38d872d04fe1c0254ec1e70415) (ReplayFast.packedGroup 6 0xea42714861869e217e1ec845510bd105e20b847d0491217e069815a90bb0d641fb485b894a057242cc15d08aa13a41e4485786062156224845090a3019c0ae484f84220aca426c28f0476092a425c3b715bd212611c827d04952116125884382ba20f622a848c899b133409a483b8836112418044d589aa0cf2203c169080e13a241cc2c107b120d605f80ea90670d2c1ad8af890630d2c08184ef08ba062a417c0bb01d520b60268195009520ae0d9815280a7017c0294827875a0fca411c9bd040a26e2410c1a9103f11a440dc4a502b513f627e84dc90332ac41e3481785ee0c1a3f9c217042a25c224acb27154d0ad624a82b48e5305f41e94713804a01da037c481083d007600e806e8dbf0d540264053805e014a36ac0290626037a34fcad508d51a5655583f08b970bd418145b9847209dc1254509859e0fa203dc2cf04bd01d603d800700e9141e23784c289ff0d4c1f444fb873a078e0ca835507d107660ec800b03c513e616b82bb05cd01061a3804089ef1214256830106f6092227ac0c702b50cfe1a584ef088a0cfa279c19d02d10d0620d8471068113c627083c685cb121416c84a305c913b61d283c889d711340d444e384f6135a26dc4ef08ba063a26cc15106e9135622284ee8083010401f84d489af2c9c1e444d585ee0d0206cc00701b1134e011804a899f009406f44cd873e037a265c4cb14b6081c52b44cb83f6080452c44c780460132262c2d307d113061e083f6839307240e3839a897f06c41f442dd85ba046225ecabd02bd12ee0068070896f0084092804c836f06dc0194105802a0154082441186de0fa2123c01103b905061ce83e880df091c037400582820012098c3ff089504b623683d8825304c41f2812c8093008409480a70091077e0e081de820b011c208810489630f6423681a8895f029c05483e8838707140e1839a89530084025416782ce129e22b844a893f107c24082e4893b0afc1c6c41906c32b540ad41778896056a0b7c01f0146012a0a1c16f071a05da001c143000500ee01d83608937009456341e98e262a7a000c001106500e60168038820b00fc0824095807a0252023c03b008d00ce01981e883d700cc0f54081805e0202248c4e309a5122e27184ba8873138c21c446f89c612ba20ec4f30839053e275814e88db11bc236446188de118222ac46f08a9111e2378446890312a4253447f8952126a23ec4a9091511ee254847c886712a42194471899a1312233c4cd09791196266848088c7133423d4449899a12c21ffc4ff07fd111627f84be887b13fc25b443588ce132a217c46709210f6627d83d8883f13e41ec441d89e20f6220dc4f707b1106627a83d886fb13641be441789ae0df220ac4d506f90ffe267837c800b0ffc00243f987aa0fe21fec3d507f90fde1ea83f687f70f541fd42618742098218ac39f0629099e1d0826684c70e84131425f8742097a132c3a104c90f4e1ce83d28827000441d4401800220e21f6c00110690e4e000883086db000441743378002208219ac001103d0ca6000881885bf000440b42dd88a209c626684448427064409741bf85de02d20dec001105505960688ab2817b06f40df8189017a2bfc0d140bd837a06fc0b28213044e042c05e822d80022c3441042278002209a109c0010312208a0dec001103505960b28393070e05e445a81b302f905961c9838702f20dac00083d51042206441e8833107605940de41bf800220b20dec3ef0da9068e00088228283131c20f4113864a03aa073c471081502de01481dc80a7014c2008080800700f402f816516150006001805700b202dc431886f06da000205bc141016e062446640b7828202dc001805700b2039c089822d0312215446788c70672068c58188ca8347000c02c8141031204e44644141816e039c57f889f02770c9c0f94113822622b41b688d882730bbc11a40e7816e2bfc073822d027206244668855119e09bc20d87bc82730f5444e884f114a229c13783ef0f81039e001805900ae02dc57f80e702720db420b413983122322073c89706da228a001c0b70276000c43581130001000e09d80e7016e2bfc580802d045a050416e8053082a106427684c7085e10f423f849d05be044c001809504e2089a001c3d503460ca40c488cd118e0ce410987f3000606f40df82cd07da04e408243298312233a0d1c3d5113a228442788a5114e0fbc0d187f285bf227c0c488c484e3025402f818910a909b620e8052845b02dc57f8271031209b20a0c22d027e05044628113119d08b657f889d113e044c11642dd85ba119443888de85bb044c1b688dd04422362138c8cd0562231a136c8a10562229209dc13b04e1089e02f884e8277089c09d80b715fe233444e88cf10aa09bc463833905621ef2113c227027602dc57f8b01005a08b40298419098e127413880b715fe21140c4826d114109c609d8001816e2bfc0008b1110e9084e19c821284db213c452826f07de0ac416f422d827e136a113c13b045a08ac47140e781ce22a405b8aff01ce225c0c4886282730d4455a411387aa0ca2073c0b7093e02dc57f8139005a039c422802d016e2bfc09c80e70226089c19c818910d9089e58088610892014c42788a5082a106427684c7085e127445081a387de017c1588337066a025416e82df058e09c41368ab48227)) (q (ReplayFast.packedGroup 6 0xa2c5748ab4809b0134055c023015505b6035884302d92f5e19d8bd586b22b6a5e9c3ad0ead090e006801104852df60358b7c972707345654b39819a2ce23cacbb9161d122614a8b9288cb0b243ca421f8476084414581cd0466092410f846509112f461d58b28979f0d441a486348cb70d441a4865a809b013405541db801200440ed4795858a0afc3ca4bb986922ee233bc34906a219da5e4c3490f452f1e5e48bc6970b0a345c24bc9851e0a4c3b847a78f4e0a6c2bb470797921c1a5e6c14b034d2f2e3f0823b0f492f2614b86f2978f16542b2828b0ae92c5e5e38b1717862bc62ba8af10f212f1e5e48b85178d2f263c587a5050a1d125e3c77104f21f1a5e2c2a904bd2f0e14d8281052e15625e0cbc105120a743a94bc18aba0a142bd42b789de124c15b4bbf88aa0b141ec468b86920d443454bbd85020a5c3ae4bbb86920d443444bb986a219b25a2c23716892ede16c8710976b0d4c0a0489f913e0fca1f8c23704bd0ab658f80c909ba2aac15683f0968b2d141324bb3818e2c1a5d8c0cd02b51e6e16182bb0f352bde16c8af695ab2b541e54baf85020a5c3ac4b4b85ae2d2a04fc045013d0676033819c975b0afc16287e097570b6c16b87c6975300dc0484ba780ca2b8a5b7c3a707521f5204fc06715ae027a33dc02703b913c62788b6e8cbf033433d464b8c960a1432f4b8f868e2e3a308c2cd058a18425d2c2c5059a183a5d1c2c50ff92e561a38b9489b30d5426c4aef95de0f1a40cc347103221125d0c23d0f212e7e16280c8973b11245854b9b869e10725ccc23b172f08e43df446b88de11aa5cac2f701a20c0a1f8c35b075a0fc227bc1d309ed1f0e16d87c2972701ac1bc4b91869a10725c7c34b0c7909464218250971b0b641f8441b8592106a5c5c3b507fd0c6e17c835b06352e262368162970f210c1c14b8584f60a443a94b7f96fe107a5c1c06b0a1d2e060698aa788be2a9a5bfc47d10912df6421884896f70bd442bc85702b52de65bc845102b52de617b8449060522161ac888496db0b245b64b7787ee0d6419d4b7584620d641ba4021804201425b9c0d309792dc620d847116dd2db61a38b6c96df0be41ad833a96db074c17b883a96d70d341a8867e96d3076c18a4b67868e03225b2c87509692d8e0a3812e9667074c563437986f221622eacb330ba92d8607981a6833b06742274b5f80da2b8a5aec349112d2d6e1d383c696b303442e54b5780da05721a0c34906812d561a4841c96a70bdc1a3888496a3024c2f04b4f95aa0f225a6c3af05b610225a5c2d90f71270e0cc89c2899b0ea42664b49801e002c03b4b4786b61f8a5a2c06502b92d0e035815c9683061c43c497f85f20e9c4bf434385f20eb41a14ad983362c7c56c818a967f11f42594b3d84f60a443ac4b3b95ce0fca59cc45f079513c61d284f109852cde26f83ca966b208c47e4b3381ca05aa487c07d121d2cc6036806b0a392c461478b1095ab237426f449795aa125a595c00b01bd2b960c78ae502b50d0e59583428637079c18d434385f20d6c1a14b2f85f20ecc1ff4b2d83a22b2a4e1c4eb154d035e06b8314936f26dc4e183ef13812cae24884c2819310740644b2385160a343bc4b2185160a343c14b1b90ee094258cc3b907f52c5e145828d04ee1d6a588c28b04ee1562587c3a509ad225e59383ca899b0a0426b43df87be1332426c2c3112d05b615e884c8077005401d40c1818205b240bc347102d16e60ce8aea87070b0c2dc432186420e0a1a0c2f906812b5e56b815c909301ac4244b0d85420f4a585c0cf069e172a584c00d000e037a0b6c16d01d92c0e05d80ec9603009403c4afb859e098257cc3b307520ebc4094af585822bd2556c3a5155929fe19181f4915322a407b8a7e83c70b440f1438387120e0c1c7839515e7030c0754af184fa0a0c14487a4958f0d34180497f92fe0f1a55ec0f312092ad615e823b04912ab655683f080df01bc1744ab387160e640bc4ab1837a0fa254fc26f010129fe07a8a0c91c70f14471820c94b713941e54a5991fa26ec0ff89bc94af295c49f820714c5295e10081f9127928ce1d483c8941706bc1f44a0583fe29fa4f9c20914dd27b61a780d302c20c2642a830889fb13f458f495b960a0572479c95b043623ca4e8c0f51431260e1e2897f87fe13724b8c451087603f249cc2f7068e0c0a471c47b09cd2386063816091bf0c4c26748dd894a058246cc1fb14cd13fe1cf84fe919f0e941f848cd83362bca465c0d102b52326462893e889f113c0ae48c785761022462c1ff040a298a458c35707d122b613589d09153281407c8a32914f03cc07a8938914b21540ad48a381ee022c4d148a19212021c47d4695928a27b404289c089431a54250489f834e22762368504913703dc07a8a0a912f01ac2dc44cd87c2133244ac07700e2223e169825e911b002c008824104c5221e0eb80250629221620d847106751266238849891071114225487d90fa145c03585ec90fb019c036856e86cf0d9c56d4871869a21c243dc1d110ee09341bd830710aa057243bc48d10eb11540af484585ee0c021bcc379108921ce1e083fa90e3073c180486f80460142436c925147207ec51d486b842a28e2034c2cb00d22122434c2f915690fe61df83f890cf219c4c1821512fd219e10b821b13e5218e03782e689c7) (ReplayFast.packedGroup 6 0x4d219fc2d9093d0b7608184da825b0cac09642ad83362cec0ad412d80de04b45dd833f05b904b6037848b055a1e4c1cf8353025a09d460787d9014a2bec11b897f0f020a143ea4793855a1e4c24542ad80de19c4156411982060462156c2ad0d1b03342644671963e116e274834388da2fa2096c48b025a116c3da8bbd10060d0c1d38b04825b01bc0968bc109170cac245868b00de19c416e420d806e083216ec73f0d1a306c0a580cd05ba2ec2338cb390d0e19c41d38bee891701bc4c5833f867e122a19ec1031762220c19e433f94521cec39b872702060d6c10882bf067d262e037898b09da13a42368be9055b18fc31d864106920ab2514c19b103d28064c283c8903f033440f498f821e069a4c5c4ed130b137c2528bb08f6b26144034643858a0e32096c48b0c862eec5d6812d0f691cb6087818a8c87190c3968985819a056c1a88bbe90630fbc50945038202062a245c6430d0a1a240cd83ad05f20d6c1f985010a061414252848b08da056c5b0831c8f6b066c5e64795818e0e323c7c0cd0719197e1a98c3289fb13f4528898f022a284227ec4fd021e045c4c544fd930a0444504440d83360632204cb8909d10d0e32f815a83470d44587406f816601bc1cf835303260b4c605406f83260d4c1cf806f07d20aac613406f8346064c053835300de054406a82e7821604ca037c1a305720d0c18980c706a6307c15587b505ce2eec612886300de08c460142e789da139c24082e706b2102427e434383460ae40d9840d182a2bc45c28342881b10341558a0114a606245304343818e051c3c7865b02062aba174c10315c9036600680d885171efc10887d68347064c0538353073e30bc14583e90556100416f8335182a045408381a285cf0dd411882e918510a2e15c8353014e064c6178c1f06a630bc3da8353185e0d0c145836b03690a2e155832b0516041c41882e717762c440668a2f07de218a173c4ed09ce12043ca82e6906319dc5878bf286870d4c0d98c1f068513f633b80c886870aac3da834306b20da46158409162203345148985042e28aa204caad05ae2ee40644343846a0dd2145c3430e0e2f2c6168c1708120a2c3ce43438f6a13f433b8b0f100a0d0c33c44fd89fa20c45884bcb8cee032460b880506872f2c40087e102060d0a616c28d0cb603223dac68b112e1ed4616880689fb13f43cac2d70f2930ce004801116d130ae6148c2b184920c620488310fe130c602d8080985f054409b4c2d902a1e1c10f87f4868708441a1440997762c4416b8409075a20c44084bf3900a30ac5f94c1f8e0e30545e18af0962319bc32e8b11183d30ae0668678985319dc5874c27962e1002612c7a50ee21f840e6883d02b5308e1a9839f18152f161698bc498432eac3df82d90fc1307e4218652983b250c52a80f71481306e60d868c8de3066437840a786a602a41cf80a718152fa60cd81a8903f207c5e64bc38f1e0d2c0644ba194c22a0c1f78a84972f2e845cb879c89e7056c25384f29407066c4104407874a101c276469d83361a72499c0cd17d1226e49989171136280a5e0cbc3178120ce06680fa85170a2c59088330efd306e08188149833066c577415782aa055a60bc6530cf20a2c32e445b88b61a3260ac64515e12c4633c82d70cdd24ce588893282af055c0094c139826155c14d874498270a54146855c98230d241c64c0f97f6061c0de4c0d858a303234ec19f0d39303611982e8981702f41f44c09821604ba5f2ca4114362f1e07a894295e32f1c578421f8692087a588c0f901e624922a9cc010aa509ce11e82db04e51e9e22f84ec8e0f2f9458887a68df31be4380870f05161cb237cc70705220a3437c4be58f0e1ed4145880696230a4414687728af72f942c282db0af52ba65888ae89463163c16a8582926728c444d8932838705640e1406180c2018c1cd4c0385ae1e743b3823318052dbe0ad845509d22dba603c0e510012d3615f8b4c96df0f1c58f8b6e980b0e9c3ea4c03839a0a2c5494bfb85a20fa23c9c79317f60a4c13c85828f271e4c2bb82870e9d2ff66018bfd052609e42a34c038e0a1bcc14385448aa7154c3874c01980209ec60082950a8d2cf659e827b052a15e25fec54304fa1bd25fdc75d04fa159a59ec56b05121e2232acbfd17f60a4c13e875a8aa71c6c13e855288b7116c32a47d98f0a0a143ec465785220a742b446458c8a0a4413d86468c8b195c14286448f1f2cf43a582850f1d300637982850e092ffe2d582930f0d2ff63c88575050e1d325fdc56504f21602184c30902b52fe615f841897ef0afc2c64bf5830e050a5f9ca0914520ce45174bf185ee0cea5f7c2bf09ad20f641e8ab497db0afc164879c974308ec5d04ba7892a09d45d382608d830a043604b7981a60d1c5bc42b7857e0ada1f8c1cb07e1296e52d830297d70b6427e4be9806e245a5f3c34f068e1a22271c2c909c5296e2248a5a93070eac4c142b5875e08f416d82b507e912ce23d84b293d302144f444a189420b9a573c5b915ce056a5f2c2d705b215e25dbc2d7176d2f8e0688b7897c31a7c0ae4bdf894a10aa24cc49906752f760358ae296d70d245b54bdb80d60942574cae90e820a0c2ab4bd997b21d4c13e855c89e311a40b142ad855a13c25ecc279052615ea574c27f053215a2172c28b05ca2b2a421c1cd0466))) (q (q (ReplayFast.packedGroup 6 0x1f40464077804e096c56480768de301943788331065e193432780d116ca172a378c34d0662193221bc43701f91a7e068838c84ef0e9453c405984ee016234ec19b16291a663c3877305021d722b9c0db01be0d542b9437d85ea0ecc1be4325864a03ba348c3a7160d16b658e85008aef254410b894e8aab219c4f84541839207b2298c8eb00da019c2b845258332067c381450b869a0d24406408d80ce02345ef815c894307240f8447383361a4221ac2d7094110c61a8866e881f3084403430581a20c140b044078fd22d1c3f243ef833210c21f0c3a9074e1eec1f0832b0f710f861d484cf068e1ef2182c85506090f7e007800b00e10d7e03580670bd50c8e1f281b4827b04f4191899d0116242a191c089010e23f20b9c38b073205ca136c151036908be4b0896307de252a0b8c223040a255a0a2c2cb00da094208ec3570629044e0cf807d0512101a073c27b00b102fe154826080b308e40e982c90491015e42d84df155100f61cb838902e100be073819f023900b619181f2800700b44b488e501ee000c1ef896c805b00b44bd8965005e2392016c113017e25ac4b3818912dd000e02c802d12ca259c4bc896f005e25a402b814507de00f41368003086a09bc1af897304530c5c0f94059845225d2017c02f045e015e02b805907c225b2117c96f028a25e41f7822f12ce00f4136843506be0c5c41a818912d50f861b9897687bf0dac4bd43858d3e2ec2111c22312a607fc549422383ee07ec4ae422198262e1414e82970ad907ae14a829b0f3d053e0cd8730827f1a640cc86ea826b1b9c0cc8732824b066c0cf8696823f066c34c411d81ce06642aa40e78a621502051c69d0de1011e17a831e807f220443f821d107d00ee5988576803f007c033806b0b59007e292806d0a1500663f989c8802f005c4e6821b12ed005e10e821512e900360a880e7073a05440c38017023e00341d08151003e211c44c885306e6021445e8059005a2304110803b0816006201dc03f029e04fc459401f8146007a00cc39f074200640ec88b6802f05444208125002e0544086803b012e0e741d0818700ea0e14423401787be0164092835507c2047400b839d07420544086818710822194023840f08e603d4444836b026a0c9c46183171172088c48981eb05121be2432c39d030e0e8404b807512610f7e1ce8151030e2b8a1c2c09910c9049608e839f073a0e841b98333024a03d4448832703c3235c0fd88d2824b0e741d081510412061c37c411d824a0e1408e83df073e0e840f0812502a222ec420c39d030e210245dc39d02a222ec10d8187116d22ee1ce81871175007e00f807883c300a40f0482f804e01e21c2c151070904960a88125070b0e745a0400d873a05440c3882f073e2c2443c800d06fe0e140b980e901ea2222571c373117924c6423808510a5244e1cf839d01a21de2423c39d030e211a417c15101cd04d641a882f0269234e0ec88d281cf0e7407343df8022002c1ef41df83be0a9c46a41df8046077a475c51900d617ba298c19b0a6105e607581788e3b1b340cc871c91cf0ebc5e942b786920ada24cc06715c5110e1688b1085bb0d2c16e42b384220d2424c82b286c30d2c08c83610885045e592815a8223045c08888e7021e23aa088c111022a2452474c0d11231045e4748913022e24c24b8c97102bd0566008800f02b12d861aa814096b70b4c0c987d4968b0d2459dc2cd08392c9e1a38be296470f5c2674b1187aa0fa206bc35703ae035a587c53500da1432582c39d07420a9a42bc34d10ad2be61d58b0695e303440668672905303341cf83a101a21962073c187105100ce073803295d72c9c5ad483b85ea20ea218c3ab086128c63b58b230e8d077e1cf83a103bd165e03585f28af715ec518859695cb040c0c74ab181a21322557cb2510650c761da80e517620c7421e844a955b066455281a702022d8a262c3a1032a1312511c91f0402288a123c009048d133e0688856817702ec26748cf85ae233a427c02704bd1ce611e884e8d331ce40cf869881030344066863080bf017c0404a01850a0ea4500403983ba003c0384015802a00e20e1c011001e070a542c0bf01d10c86190882f062900c6017803102d5084e1aa821290b701ac42d4857960e0ddc42b4a7985362d3a530c2cd0191294e166889689e70ec427941bb869a202a061c0c301d900ce11281bb006529462428478946f0d545624a2f858a27ae068834d071926661e182a890b301ac42c489d913a2fa24c5c199031925fe11884d891470b1420e488385a62b42201c2c3051a100a422c4a507fe107415c8b4482cb0bd41d3834d02c91f661a38bf08fab0f5427f47b5868e211239fc0f51145006610280190071014e01e805280e7009c56480728df30a9c45f465f85922e4a275cad715e910c627583c68673019c42c42e788622bd2172cbe117d104f64df8943010a27aa096c2d715d5041616182e481730e5c1c48172814f08ec127406f825a065403782d3184501be195806f030e04b40ca8353073e2ac40378187025a065408680a706a6025c168810501aa0b9c08e882f028e0aac1b580b90df21c1c57883a5183104160ca83530cbd02e65298a79148226644a18a85027a02e419c81048de31bc439f4793946e03d449d465f8916136e17e865e893f2be4602448b8216) (ReplayFast.packedGroup 6 0xbdc1e484df09a208dc5d382bb0ed1100e27984030bca1c1c5588a308e0f13cc20185e50e072ac427684dd15561dac42187548bcb027c3bd87070a4b0344553440389e6027c35783a50d4e1a8420182d90d4513ce05980e6892f0404109445b813e1abc55886a8882b088c16b82db0ea5039e20a809f019e039c24b845b0a86044c37a445b89c6116c0c088b510fe1494291855901a613cc1348ae68a4b044c32380d31041138e2af81130ea9125e04f87030ace270c144875c81cf105424b84e30a4a1bcc60083ab0792137c24280e68a4b099422d44e387561d1c14a855e892f027c3bd874f069a138c3ae4295852a216220ac09f019e1abc3548415019e125c1d08181116a078c4774497869a1a8427186a2882b1a9c5f586a2870b0b5c463436789f21daa11fc093058213bc22e8b1283a72d443b040cf819e149434740cf8332066c357409f90e6125c1c281d30e96033c1b385df0efa25cc11f85e50ede024c04f4367859e0a8455d81af07aa0d9c0a04385819e125c1c2827b0426042c004804a870b074c3a580cf092e0d541ea81910a120cbc3be834d082a031c5818385126e056c2298433047e02340338af50ea124de35288bb0a65125e1ea81d310fe033c06d80b3092e0f5443f8969176211442248b0b164e24da4b4c6270a461924323865101a201f410889d6892f19343b0876b0eee1d545d882d5092e04822f2cb270bc91df6354855f0bc21dac0468754870b25a42ee411988d61df2067c385019e2c9c37f40cf870a1d2c197896b0ede033c0a5846b02321df23b7cb270ca10e164b586fb0c9a052c1c281aa882b1db43af86a70ea61dbc108823d082925ae3a5896f12d525ce593876492df0cbc4b68b270ef925b61a685fe92d70f540e9887f117317843b080930abe019c45c49698bc616ec2f285db0a1e084403e80e513c524de1fc877c91070e844414133895204ca479c34d099d23c635382bb0d4923be31388ef01a6117a046c283011923be356853315521a8a442c093047a0ada2efc2cd058a177a11fc55f164e158a10ac23f110a085c10a8990910b299410e89948aef15dc4798215043a23c211fc99714ee086c53340ab85a60984133823f015521a63bc855f05121d523b1c2bf0ec521563b3855b05121d42055c0ab03b9192e32582810c8d21260698652907701b45c1474b87f20cca3a1c3a91651141e42a88fe89130b2424444f790ee2122073c0e70de9113e033844e896b0a5427b449181a20bd40bbcb8b02ed121e46588551615046608c8938882b0be42434119823212d20e9c41503a61d0c3a3874b04220afc2838ada890f0ed424884c317ad074e20a848703a62db43b241d383a60d3416488ef10760cbc3be448787f21d8416487750eee0be456d82110692221220ac4150ec21d0c3b3834d0592106424380e70ea1105615f8869069a10543a68aeb07f21d2220ac3f90829141e1ac8b52882b08ec0e9834d057e24dc17b87b50a0e11241ac83f70746105249bc83b0ef9141e108850690d30afc3a3877904761ddc1a483f90eea0e9c43448ef83a608445ea850689ef13dc59b482f80da20bc00148e58e9a074c3bc48d791ca235a2bbc57711dd247e496891f01e624da47dc9ab11f603d44d1496793d226d24b2cabd120d258e07a89da898b0d5c26249558332263c5524951832a04ba4a7c3491651253617a830486f301ac164837887770eec1e94931859e0bc2489c0f9125d02ae01380aa921701f4279461387ae2c6a2fcc2d304cd129e253816a8a0f1ed428387d8888f180c2fc82db0c250466223811890cf0b3c133455590ce15544c0821d13e920be580882f06290df6068887506f923fe17a8ac68f871f0c3fe48eb85ae0b543ae48e597821dc4141856491af2f042c0875b05321f1a469cbe70d020d2c40545ff81a22dea105c279159629441054493832a182c15f85ff0c3e0d2424984ee8c470d340688308892708f4249812105b6188c1fc8b2f0c3521c617a88709193019c0ae8bdf11870a645d448c1869a145a2fac5cd00ce150a226c8ff0112267a0d4c1a9089a2c7a01dcb310076019c2fa4079801e002c03c4135812601b409a48bd86be01b42b548b9858222e245dc2c10126019c45ccad7013922de0ae8453080a2ea22cbc8b700ce165a45bc57500da146a258c199096122ce03382e4904f2aac413465783a2051222dc45b09d904d656b8656824b049409a4843833e2c52420cc210fe913de1a684f68e730ebc5c6411986960462090c2bf0e710376167884080ab048406e401580aa0052109c1510425127e1e1849e84f70d5413d465586a62da2161c2c31085127e1d2849e84f70644617426584f6195210fc2bd043d07060e081c704c9088e3a8876905b21d7a0b8c171044608040fe81f912a105c60b888b3040e080c4aa48b3951e08244a6417182e22a42458c8c914dd226616782a105e115ce2b98136896712cc54e487f86aa1312432c1991095214e1da8adc908f2b34519446b961611ac0b148418542098227bc2c909ed20fe1cf88b08fe70d5456147bb85ea0d3455f88708a130e84284417182e22a52136c19104d9195e03682cb013915b61a3834f0c8109ee13d82850cad09ee13d8289052a1d0213dc55704f615620e4cae917b21d142b682870f1505660ac81c88df3039403e816a811b)) (q (ReplayFast.packedGroup 6 0x91446c894086030c0414c827f0b010c062ca82870f8d0bce179894103fa24fa179c20113e50a061378a748417082c534408f806e023a122c8c503ee24f2105c94303f629c20cec1cd0415039e0ce80e7057e0b3430685f70636181a0dcc2c5057e0b343014185853a0a142be4163859a0afc2d740e7857e0f82070c3a707521c5a065c1cb05e60c5202ec2c51651015e1668bd08083119c18f403185ee0c041f883fe800b001401880570afe158a018c057053a0a243ac8005800a00c402b8537050a14ca018c057000a0a2414e86a2803726141e34005800a015c00d83ab078e1384333834b00620a145fc857880632fe42ad401b87de015c14e82890de90016002805700360eac1e384df168a007628982850a1d006e02b829d051200141d583c709be129442885da800b015c0738163030a0eac1e384e908da137422b84df00fe12940ca809702b6057401880c7000a006c1ab8aac803715bc122834917a1001600d83c709be038417b80411032032c268805d0372001400e418587560f1c26f84a504ea2f041d0815d00ca2bec1c881e282c7015c07383ab078e13a423684dd08ae137c252815b02ba021c0b580f30355039e1e1805701ce154c1e1818102c60e8437781e3005e22d20b1c54b0502151a073c0570786154c1e1868f00ae0a74073405780ae058c34d818506f218d20c2c05702c614fc34d83cb09d211b4273840509be12940c284090b91061602b81630a7e061424486ba830b0f0c34783a100ae058c1e181850dc62c8c22d86ef092d058e02b8163138615420b1c16300ae0eac1e284dd08ae137c25285d702b9058e4e1816288b7078c39e88b482c70eac1e284df094a015c0b18bb10c81058e02b83ab078a137c25283c30a4a1cbc3478b430e19049625288ca80af015c0b181251672147a092c05702c60f2c26f8125168a1432092c05702c60f0c290853b024a1a3c3438b5c881306ac03385d502c1058e22d80570692058a1bcc4090795058e2e0854f079613a4236816306f218a22a7c54f0796137c252815b0796137426f80cd065618cc31383a705f200dc422862b0396079c47145c1967218922a7c54f0796137c27484ad08da020449c81630c61153e290869688b7015c2a7845b112e0f2c27085c088b70f2c26f8b4508b5175607c80908a9f0d241e180570a9e04943478687112d153e02b854f0a42122435b454f8786061402b83550796137c0ca876f0692133c45186d68a430bdc1a380d114b5015e290805713860eac1e284dd09ca119c26f84a50656115c0ae874f0bea17543a9854f06f603940f3831e8bab214403e85d48a431dec02b83c3024a0cac4e183ab078a137422b84df094a2ec431c85210df218fa092c2d102491dee0b4805707860cac0c2899914362f1c0778a408d1f06542e9c2d30bc905a60638af8824b06542f2405793860eac1e284df094a015c09285d30a9904961d5877a80af0eac1e284df095a129402b8b950d1d015e1d583c509ba115c3bd87150a9a015c03e86ef024a05a23bdc3c50eef137c2568b948edf06f4284405780ae1c522e9c8510ba51dae0e8824c8ea71d4c2a7405780ae1c222e0c2cd17f217023a9c2f917151d3e2a388510b9d1bbe1ea887e8db7071c12f40e78786039a2fec09f0ef510d615d843485670afc15944978d921b6c24b86ee8baf019c2fe88650bad1c1e14e87068cbf073432f8ab50f7115fe14e82850afd1d1e1aa85088e0f0a142a34609859a0afc3044703859a18622eec2cd0bb917be16485ee88072d2c20146f787560e9c370413f86921fe208fc11f027d1b1e16482bf0f2d1ad616486b48c930e9c32446b5859a17b22f7c2cd0bdd1a9636c828d0d71116e1a485c883d707ac22d469986a60e7c568468f976218f2343c2c505921ad20dac1830369170e16685c28adb15b45c7872e8b870b142e1464987520eac3634133826604ba2f2c7d500dd17861a883490ca1177615f86048b9b065441f45ad874e1a1a276c2d51005138e1a4821116e1125e16c884688b71644146856e8497092c3cf417382e62bca201c7c30fb90ade04982b687630d241a68776870b213c13042bd874a0aec16b8ace856b0a743ae424b852a164211fc2db1199074e16582bd0c0906a611c806d10ee092a0cec2cd057e17720c6c2bf0ec104b60cf812d012616b2089c0e70d5a044c2f3809f0f0e1d9c0cf82c101260ad43ad411381ce1de4356809f0f0e067c1d881130ee21e0c1a383850ecd044e05980e70e02027c3c386ad0226179c0ce85648227039c04f87870ef21ab40cf834d0e02044c2b28181116a21fc424890b0eb5044e073874d05922f742b240e7831a039c0d4845b0806044c2718855069a08fa0c6c0e708062ac42f0411389da137c03f8113033e0634049849703a5044e28781130bb513ce2528b568807116c07384f28353039c20184f30806027c06781a90df617341a6823f0ded13ce04f877b0bd20eac1a682cd1651100e04f86af0d5216ec3478be908d20d3459d40e781ce027c27984030bca1a64550864905021d545d78347033e0a6c1d283850ab51926558876a8bcb179438186a4892f067c27684df00fe1e9c5c0818b018e125c32446a58d521a9c27684dd1556137c1d286a511e20b5c4678b9b159e0d644bf86268bcb0b4c04f877b0d5e1dcc3c283ab068e) (q (ReplayFast.packedGroup 6 0xa5630f806d0f650a3632e806d0b6d0a161a78b7280b32ccc59f805882e70ef41ce8173028507061ef81c084e70a84576424b858a200211fc1cf096621c2116c27904720ecc20b41058466041202bc05711b5089e0088b2a8443060c136420d85b217da0f5c3ab176603220dac0c9018e215a064c8f3003a17740da820d0e86083406488f3003a1f3c3e584ef165211141bb81ea841b007447983490f9618541d4895b00ce166a0f5c3c107c208445bb41b5806a00120d6c2c9059a144201cc261070a00e412f41a980d613da084c3d5110502ae0ca80aa815b0b2c0d4405d812e22f202bc1fb11a900d6056803510e6015c479803510e600d41fc801d006a1bdc02e8bb1089611740848a01013d04262fd87cb0f72024c572405d8b6618cc19c8528806b007401a8109035a1ff45d1805c835b142c267405d8a160172084c8f3006a0424059801d0a161864381820d16be1eba02ec4cd0f9d00d601a810900ba063e05e887e80bb063c01a80b3163e137c0d683a5069a01720d6c4ad035a0b245c841ad972a1e8a0c7c109006a06d4084803506aa02cc0a88b1f09ba2aac00e81eb031e06b41d28587052a1e5a0c7c3a5049500d601a8109003a084c08088f3163e139c2408ba50192063c30788c10c0a0a6c27c418f963e137c03f84a502ba063c0338380806b23cc084801d041a21f401a41b582a2084c0da887e841b06441aa8151042614240dacaff045a089a0d6c8cf16ea0af2084c01d021206b42e484ce835b2ac4084c01d0212172434180cd035a2e8c1c641ad8166007408487030c32172424c859e82130074346810916d602cc5cf867282132dac084416387860cca08ec3711105042653085b281cf064c0da401f90fa034c00f401d8656004e00d88730442006c43980e7023e004c58f84dd155613a423680e70212007406441098692042414286ff047e1d92084cbe90239039e073801300360f0c08481630396127c1e284e508c6294c10685e882c7127c1a48621067216a2084c1870211039e24f83c509ca119c0b180e70191058e00983c509d211b426e848f06922fa408e87350dfe09cc39240e781ce182208fc11f05120a142b3411f856a160a08ec3490e31032e11c83fe805722a431c891c802702c45e0801b00560144009402b8442004c0a88013003601440098353073e032c01582b90d75032e1a9839f035a02f41f482b9005700ac1d2868a8057135c1a8802a80a30dac260401386560f0c00982490026006c0288873023a0d5c065411d86ae064409b839f0a4a0e3c269811c80a3006c439849f078a261402841098172156a028c051074a16b2065c2350b8101460b18b290057047c19c861c8027004c1e182ab09b600aa009c3c3052e0d4c146831505fa110c146831505fa042403a8013000e0144065402b81d61222009c28d00ea0c5417d82fd009e00ac009428d87860a3414bc193052d0a361a981db051a110e0c88c08851b21bc03981db0212032e1e182a709fa007c4da890301f226a200ec2cd003a0a7414485da80370f0c00d80cb000a09260c985d28197001426d80cb0216084a065c0cb0656110c3438bcf0bad032e00d800501960d5c1cf8221158a02a413d40cb8036001406581930786174a110c3c300dd032e221846501960d2411084948197110c1a9846517a211941d5865b0cee0d441e3828d0cda137c11d84851306032c124444380360f0c14b819300090a5e1a9839f088601ba08fc3490b69006e00d800500af0f0c1098151150a060c44d401b8d4a0cac14b85b100ae006c1d383ab0b86047a2d8c297167216c41628297112d16c619586a50b62177c16684d68bbf0e9c1d586d8852f1a942ef83510c961a9414b86768bbf17841e585df09ce120460645df8d4a19da02bc057052e177c5e8862680af16c402b862e8dc7064405e883e8d7706f425f46a58162001234dca1b128603e452a4325864a226a239c0ef1135047e5e886d9052e1aaa067c473019e079c08f468b8d16225a30ec3490a59147641a889a841b180428e861d03ce083234bc28315ed1a3e3c98a128ccf0da40b840c587360314120463f8422163231cc8a9125603cc49a44d58206217426a45d78bae225a0ddc3490375175e2eb8b288c6b18d436583b30dd118d61da83b70fa518ce29482890cc10e0e3df83830fc118c65cc824e8c530b3430d46258f221ec40f3874c8b5716ac472414f829e203a2fac2cd0f7517261a685c8830b0f0c0c288688baf0e9c1d586a48bab0d341ec45c986a21a0a2bbc78304221d9a2aac0190aee02142aa45c186ca0dd22d7c28714e111ce38e819f08e516ae0e781cd0f5915be4f08201120d14e613f8538834306843f4440f9842103c42082d50fb5156e1a983148a9f0c4c1994019802e00644e3454b91ee03cc47c450d85a60762179c2f30a19132e26589248a7f16042c682db0b550c0646b8bc1060114961678ac28a43290404489dc8417295c105451f925607e4494450d94e228144a144cb947607fc51f449784462a0a244c489114e248407b8a10891328d44898a0688b7248451581ff1449105620a80f712cd10564d8808513cd1026204892d03fa24aa204c201041229221bcc379125d0fc64978a4b03fe29321f7c4cb01ee0de652381fb1495088e20a822311d61dca18dc7cd0fce0b6c40742459162) (ReplayFast.packedGroup 6 0xbb400b8374800f001c00780d90ca9029e06880cd0d05025630f8b270c2d01e6260887880670344019405f81ca002a025c04b00be1e7a025c74500960cbc3d081cf0885017e198804b8f4a11945e4804a80b72c7c26f84a5014d012e59483a90f1500ce0668528802b0b44064400b80b628fc00a81ed001600cc51c8a3d1112222c10d804b130d016e51e886b0067110400ac015135a277402d8a3d1476089410b8033147221b402f8a428067277409b8a3f147601e44c38925147a085c09c8033148101e64ee84d3012e27e400a89ad00b628f403c842315fa02541588a4280f300544d6805b1476085c54f8a4280971b7c11a804b105a2fea02fca9f04de10a423b81b6802b017c51d81ed00be28ec00a810f050208f40e3807b00f1017e0f289dd0456043c5208015147207e410b826b036e093c23a4015888228ec0878a41124a080408789250502134c4c384411476290410b8015081610844ee89f904d6017a087c28d147e05bc51c828109a6043a146c2ef04790a06057823c849f109c02f89f8849710e420c423d849608f40e48a40849708f4152413586660dcc09a423d842e08d451f823d1482092c2ae8235147e08f452082e31485092e1048924847b08d451f825b147205be10e816f130d00ce100826b0066005210bc9250a42085c09c8a3e80c701d4038806304bd085e492810f02de26b404289dc826f290c1188a3b099609bc0b4410f821e261a048c42b012104d6189889a821f085c51e40f389be133400e40a7891e056a04ec135013a0b840538737026e043c3748199049603cc0d3c3d908c20e340638ab70316051c08084d6821f043c40983c1021e0fec40941378d0a029c39b84cf1021043e087815b08aa04da087c0a70e6e066c087818b08c204de1278135847a2002087c0c7026e051c080810f0d0a135c09a4137814e1cdc0cd81a708da04dc07983d8849f029c39b85050d3a1f4a09ac0a70e6e066c09a423d8fda20443e980af047a0adc30d4137857e1fb209ac61b089e168a053c5a3014e20043f687d3050603cc099c2d50576218a079c3491021029e059809d8c52186c2d1806702ba114c219809d01261fb2050ca87050227ba02ac06b0c2621ea016ca4d14ba03dc4ae401785e20b4400b80c9095200b402a80a101e6000c05389cb043a273a079c2f105a224c403a40a7802e0f0c498826481430bc41688017019224c4021402d85e20b4400b80c9126200b202ac93105e20b4400c401785e20b4449880f3005a005c00cc83b0bb2019c2ab401781e6005c49882f107c60b441f38018805b010c016401986620dac0ec8b0901b604cc58080550031010e18981d8805b00b4333401792620bc41688597014e072c07980c705e20b4415c8931002e17cc3a6816108a610cc05080430cce29fc03c8018802f24c417880a701e6031c16882b9026a179c03a816108a610cc0508043002d04d60e680a781e60bc416882b91262029c3ce860b00da04d42468630814f24c407982f105a2165c16882b9026a123405384eb0be504d6063887481e70bc416882b9126203cc09a85ab026e185c3f387ad047601b4173824e826f24c407981350b56076417882d1126201d42cb80d1134d04d609a832f013e0d92045c08b091104d6016893103b205c2079c3311262136c19580eb05e20b441f383e306d604d417d84d300e607bc09b845b091218e4066840903fa0a3407989b285f724c417883e305a204d418a82fb14fe05c209ac5e70e9a04d43b344e38b2e006226bc35512a10a6e11e829a8977002425d43f188120fc2262c075174200ec4df44c181a212ce0668680894f031c00e449f8e5a2bba24cc0e5094e2ec219ecbb102962aba19dc89d0d3905a619d816910e61a8a165c34b067905a6259875b05961bd40b48034891f031c01a4471833e214a19dc75d09661d6c24c8755091e132406380128597135c323849f0eba12643aa83d505961d0426285db0ab2019c275875085971d6424c8755091e1d5c19d85db05960cc43ad841b874e253a19dc41b09ae191c24f875d091e1d5c3ac82f907aa12643aa85cd05721d4411d8349042213bc19d8b8b06b21304351441b8eb211c41a4841a89af1d64267c14b09291336063881a896712641988754893f123c473819b093e22741f9449f891e1d5c1ad875889330344247875706070bd40ad845108920d34181448f86560cbc2474495819a0d82247c75b0eaa027c558875c88b7116c511820903fa2472245c915141a080450843f5913a0fd2242c4c90d221e0221fc7010ece1e1c2f38093087d11ee0be83bd030d119e0c8813288c71dfc3c3835b0f0511360668658804700a4011848a809b0b4c02685f883bb089c0ee44038fda039436941a18342100c3e74445857e138a221c5071195105e0ac81ec8757040c2974381848e1b5217ec331013d068620181a081170bf4045838101e618e41358906870324741358904811722a407c80f711590226045873f0112266a17ec2fd04d6274c4b1890886ef15040b84351889a022c043890c867305c41e784a085fb18e450642bd81ca01f44cd41c1838207c215ac91113fe07fc4fe4241932623b40ff8996845728ec1158a42841b0b5c10640d586ae0bf406a831481af0e5406b8240856711ec20f429b85aa0aca14bc3bd1619090e075824315e5))))) (q (q (q (ReplayFast.packedGroup 6 0xeec0db80d102be114422489390ffe06dc068805902be1144224893907762aec082821b050616940db80d100b22374280815f08a2112449c821b0e7209b406d813684370eec3e8410594362c2402c89bf004a04141e9838b112906de00183bb15761fdc3e4880905b22a0c3e481b18fee09fc0414105800601641dd81cb04da0cc408280db036219f4331864f01a209fc50d41b184da0cc406d83bb00b2000c0e58105019a27b40418a1b04fe1f22082c7f713da19d2027c23d143a03d44a2400387a60e2c00182cf01660cc401c400387a60e1c0018045873a1fcc1aa8151001d000e059807500b20eec027813d00061464022852a80b3016403283bb066204f42b0810f0b31016602c810187762bb407280a181de002a02cc33100ca0f4c1c583bb15da016406e81b7027a14f429b853b047e063202cc33115da016435b86a107761ae4358823f009602cc10d85bc80b30cc4576806b03b214dc036833101420eec55d8aed00b21aac37085c701a202cc08281b080b301b411285bb020202cc17a80590d4d089603682250b8a02cc08286d6844b09e40e88a6881430f4c032838b07762aec57686cd0dd60cc435786e7044a028435f422581a2037411f81b084372bb4033806d0a6903c6576832f02a203c424442178f9e066c38a42138b4e2c9c2ce4185819a198209fc34d027d00c65e0818500620d243ca80af019106162bf818d051205a2018c2bf030a0f841098217078e137c2568275057200c426e42178f7a0a242c54213857e2cf20c2cbc1000e06120e3c2d50c1902260f28089038e021c4b241e591f6152c07c80f71341071e04488a0838727444a041b786621b5c06881b080ab074402a41b1869a0c240e786a6834f0d5406d419784fe0cfa0b3c16702b9018e0318266825305ec0de4047831a04a4197852b01a2149c17f80db065e07cc0f3804707a2285a023c3b303ce116c512891d06e6081c01588ff01c612ac21e8046801f0bac0074129873a0bfc0cb82cf054204a40f180ab0722097c33d822701a20cd2094c2cf05fe0a84197839d031a00e40e0838b07220e641e987f302fa03440d383730252219c031800902f104a617f82470702134c0858128834f0e7422d83810671065e1ce819703c60bfc0c681cf03b20db20cbc18d01a20bfc0ec81cf00ea0cbc0cb89b9134e0f4411389cb120208040fa89c4832f0cbc0c681cf088614c20c6c18d0ac504be55b838d07b2051c06384610a0604ba0c6c18d164e020a0c6c3310aca06340cb809f01062d9c2b341978aca0cac20d8560831b063415c8197000e01bc2f284650dde064c29184cf0a85065e2b28b23010506362878565031a159c04f832b0ac20e9c03083c6831b143c58f8061968a137a013c02707be01c433d830b00c1062e1a7838c820b073408241818c9218d2018c347006105be1b483f682730cc40414127800e0ec2080c0830a661abc00386a7066201bc35685bb00ce129c13b4083827222e404186a902021bec576818104ea056c22984810bfa02cc1b38760820322e40c685fd0336207c32683b1034d020e2fe819f01061bec093844b02b6031c0cb845900fe062c080821302dd065e2fe81970271049e2fe819f08ae05a4425855e8107020c2fe85b902d20b6c3b040838bfa22e42808505094a01fc236815b154a020c0638955024d065e238832f0ee90606063817b065e033432681510a3a084a09cc5fd0ef2132406380c90bfa1de426480c7027200d437d416f819a193209cc5fd0ef20e941e384e908da137c03f84c9018e066c56c8083093e049e080814709ae1932091cc070db903c658180f10425047e06380c8821f073c31140b981a21f9a058c1c30cf5028e5ad80a2809b064c02640a3816209d41d080a307aa2aec1878a0a8163001c18040a384ea099c12f8063072a0d4c44340a185922cb459f8870807b0d0c1ec4017866201ba00ac63f0b4d001e0038331030e0054189803d05da0b442548214800f00f4176835305d6005c1ba801505a212a41678313061a0cc426c81b300ea0ff426280a1000e165c59a40a1859e0ae408f8bc30c8900f6058803c80ef1e0c329804985f20b2a01ec39f06a600f402480bd15720da41988139032d01261cf803d06d202f40f183fd007a0cac0f9801505de0c4c198818704160cac1988015018e043a01ec01506a60c4c198839f007a2c440248073830e085201ec353007a0dd41958364807b005418984b7007a13fc0918152807b0db41f6821d05bd0056198801480370eb444f40158172109400a83730171005600d80b9007a054c039839f007a04e41fe8353037a0fa428482eb002a01d42cb84c5027a26dc5ff857480e70ff41a9832b07ce049c17881f3003a124c0398bf5064201dc051816908c60282051c241056a026452c407381de028c347403d86d602e200dc01b061602e40d8816f02a202cc1a9839f037a0fa428482eb002a134c0398597000e26fc4de820911f9006e05c81b102de0d4c0a880b306560c54190838f007a1424027801b00ea138a0b7c39f06a60bb460540b9816202e209bc831143902e609b80b902730ff403740b986a604dc1ba832b073e061c09c84d3062a02e42394139830e06f455c819702522bfc44d413786560d9443981810649001e32985e7008a1d341a98007105d043e242843e801f) (ReplayFast.packedGroup 6 0x182c3df879d172e0ecc03683ff09060e0a078c3310ecd028e04f801d000e031c3af82c5071a0d243b2409b8136046a04cc76901461fd404c88f30fd1026605187f5003a028c3fa8099018e163c19587ef074e2d3c03380170c19028e19780a281d3039409280d1086d028e19887e901a20cc43f487ef0202056a04cc58f050e1f02045c0d11015020604e840302460b5402fc05f0d9501de00381ba809f001c109401580ee169c027859d05ee0d1c00a858d057e2fe420f846f08fe020459985748103163437785810a7e048203bc5a70b1a146c4428580809f163400385950576169c1a48211083e11fc5518580802b00545fb85a70756013c1a0859d00b30cac04e404f8a5e2de42d3404d8ece1e0c14d8770808705fc10a402980ee0272001c32f066200a40ec8043046a010c01481c908022bb41ce800316062c2406d822701321c4c0fa802d02e206340d38415020a23d410e89528007000c1e7804d008600a40e4840115da0e74078804f02e205640f8404f839211940c6808301a22764490807d010a086a014c043009a2bb4014804f00b2223c2fc823707220194198832f10fe0204095815f02cd0166014804d00b20cb418781ef0362220a02ccaed00b2091c0b54059865e013c014804d03de06c408e808a809f00a4169804f00b20c4c12f4059809e00a41c883111105013e01480db0702223c1c8887e8053013c02c80290626077202cc3310086013c02c849b095208d42aa40598006013c021839d031a0cc424d826704c60f741e78399046a0dda027c04315da2c64051804f01d215ec133826307c60e5418a805901a214ec2c885170b0e04b42cf4059924628b451082070319013e0018aed01d2013c02c40e989760f7c07440a3800606cc05140b1888e0b640e340a381460cbc0c240a3809a110404540438006010c167804d073a0bc40c481af0821013e19780ee808702cc19781f300ea013402185310bde013c0438b7d0e91021e01b82871205013e2f78531031a15c40e6827904a1010e001804d15da028c118804f031a06b404381e703b602c407680e51256010c0d988a8809f013400180a303620e740d78ab9009e000c03a8aed03d9021e118804d15da06340d681e70162039404340b1833a14d2051c00300ea2bb405184d302e200640d984a90161028e0018075009a2bb405181db01da07940c681e7008606cc01541e58006010c02c40a3800601d457681e5014607b607780588147000c03a804d15da2c0c0b880a3057a06cc350827d034d07960b8818c8147028c29880e500fa277c4be821d13c906c6200832904d60e4a0d3c18d003210544814189882610041348328810300cc0668081121e1bc2074c04d00062bb40d980e903da022a0b5c32f01d9059e0b382870a71059e0c682830d4d057e1db815f08a2112c224845707fe059c0d889390ffe0a0c2d04167876e03941be82f902d601f42cd412b80062bb40d98a1f091227dc54281891411041609584ae820311442248870809b0cbc026405983660162058c0ef03c9028e587806700d616f204cc15101b5013e18881a6809b07cc576804f0a6e022407280ef02d20414027804d15da14dc04c815d08a2112404483b501ca059c0e588ff0afa03bc0018aed0a6e05a419b80b1014623e410089ae814701d412e80a3033e160a058c39d020226c204cc08915da013c29b80e5009a144c0b4806500da15a411180b1010e134c0778989013227ea111c1f103de2232058c04d02d2013c289806d01122bb429b80e5078602c40c2856f186210a4217829f04170b8411a418595da03ba058caed02d203bc1f8408781de0412027c169011201345768037009e02c40728aed01de24bc04389068163019c2df404f82d20224026800315da013c05883df03e212ec076818501ca1b0c14c88c3085606cc25288e1091106160b4839d020a0cdc080c3cf004d02c601b8903053202c4361404f82d200dc044804d15da013c03a890305261ac4058c0e501de23e2027c08915da013c058862b019a05840038451173a1b12058c2cf15da1b24080816108a2112449c80b082030b3c57680d101631b8c362404f859e022402780bd036d013e0b4803701ca25c4003804e809b0134197808982d20cc408787c880b30224244404f81a20612026c31700b208a40018aed017a05a40c9839d02021a6427d804f03b201341e780b082032bb400880ed05a60b440e48101026f0cc40ec410182e20cc41b98227091101661988003062e05a405e81f100b20b4c16881c915da0e742868171079e0dcc121810507de03944a981cf0d8901660c9839d0d3213ec02781d90cf60132027c41102e1000e09b83d307160eec55d8aed0662040400181c904c6223c24d83df03e203bc44d804f06e60bcc111400380060344198813700b20f4c1c3838b016601ec022807501b62692080c00301a20cc409b805907a60e1c1c583bb15760404059807b008a01d406d89a88203125c0f9820a80070cc4041800307a60e1c1dd8101008a07cc11241018662020c55d8aed02021b14373853b0dae0b641438a82820304040014137866204dc04183bb03de000c136822581b608942be89330cc1089606d81e70b5e00cc50b421b850a189a0dbc19116c104de00182f503960164182410586f2147c10382011489000e198800300b2)) (q (ReplayFast.packedGroup 6 0xe840ef4079960a04344158079003221e445f8291105101e61cf839d01b601e200cc123010602cc00c406987a206f200cc12301fa020c001818d02d20a8409682e1022200640ae844b08a6115c23e8107021205ec08c811700d2178a084c12301fa05a40c682a10d4201a42dd4107875e067c56f40838232044437e8123025a044408480830336041c32781950226049c097411382221d8a083ca290259020e08885e3059a04b40898107010504b607e811102320bf43c0412381fa0cc404180fd065e0444517876c82330cbc07e411181fa0cc4041811113d5044e19880fc822303f409c83d70bfd04261f283e307b603f40848113022203f41978b270dfe0464328411781fa1db414b8748822b0f4450a411181fa0cbc07e800302220f8c1ed81b70662036c1e880ef06e2226a089c3e501fa0f6c1f18b60822303f40bd810b86e20c8a084cbb5010503f607e810901b203f2084c8f3010504065ee801481fb040407e800b0ca504063b3808302021dc415d89ea820f0d0c2ea410181061d9c03b82bf0d3d03f6086876702021ab408980070ee20aec07e832b000a02743c1804100bd03f6003877101fa1d9a080c7670202001c439877100de0aec2f3809305ba1e0a080c76701060d3c069849c81fb1e1c037812d0bcd03ee2f6879710fa13aa079c2a5000503b6198878c81cf01041fd40d586921cba04fc0c9012b031c010404181e60ee41e080bf01ce010437280d101d9010602083d506fe078c1dc80bf077e0274073809f172e03545c5844b16ae0252079c3b9017e0efc04e80e7013e2e5c260817701db0ee41e080bf17da035436581a90029039e003804081ab010400383b907820efc05f809d172e1af424887ac819713845fc4041817e010204fc2f505f2202a028c7d7052a2e1a020c09f00a20ee41df809d07821af407283a300161ecc32e82f917621144312804080a3027c1dc83bf013a032c1e083a30016014407280d502d219943eb80cd093212540b58049014205240a6835d006e014a06ac23901ca0354329868903ce0be426884b9063d035611c80e5019a2ec419e80ad08a2112c21d83ff01f60be40a3861f01ce1cea028c6cb0dda002c17c863700a2112c5d8409f877203543d683b90f9a1fec3f382d50fce0b0c04f40d587720efc4b6809c81970ee458b40bf817e0fe40b140b180160012038c0b1088e083430040518766032a005c051018e0084038833100a2031c0058089000e119406a80ed0f061ecc3f8815b1642073441e40ed800e119460840d598222012005c051000e03141958331001621cc038400b8c2202740638b0302fe002c0728c110dd901c600b8051000e0cc418980c7065606e4079807114d629ec10c838c80e32dbc207405186620cac003807101aa06542e9806f09b62c5c15180eb00a2122206ac007018a02d2038c331018a05fc19580ef00e20074198832b000e002c091800b013a039409a86ad0466070a038c32b01aa03b419880c502fe01c41b5889a80e30cc4195801d018a156c0bf8389072e0e3c1cf84a100e103ce1988187018b031406a810b01e5031606280170626134c13d40f3818a05441ab801708cd03161988184817f00741958873018e0f0c0c08b0681131bbc00240138112004a050c11701f9004e00987c901a2008404e4013813a067426f84a509ea004a040c0bf01421c2c040870f018a1c2406cc0f30339031606880a106061c2a05fc0bf0e1e001c38480a102ca1c2a05fc5450de600dc003870901421c2c3828bfd03ce034406281ef03e2089c05f40c5823a24fa05fc1cf123502861958709065e23cc387408180960cc438486f3047e1c1202fc2f90201010e40283610cf1008622f819c800b010c198800506a6001c19581f300be05bc1ba835901b20fac05182bf0041017e01483310086017c263832b03e6153c003801d177602740e5808101c620d405080bf1776199433c82c505662a7205fc4fd022207a4100814b131a293c08a8a0c81431c043298771029620cc162824a8103007404087010ca6052c0668577141d020604086650e3603340a5848a8103079c015405f8662013600382a8808700a40a9402182d217843a1804d0139001601483bf03e60f041dc817f000a0e2c0038021077e0ee404e83c106b203bc026805f0016079c0408a72804307cc0bf8005000e01c41898bc5004208d40214071813a01c45368a7d06320282038c09d051615dc0f38a17127e03d4050404d82d21e0c17c804c805300a40eb83d5073e0cac198830b0a9e01c41c58399020e031443980ee80e30cc4014830b0656153c00e801500e207540eb83d5073e02fc12b81090782055c1cd4109830604f205fc007066202fc038c02906560cc42a783530212001c1ea839f04b612ec01380eb07820c040c18be480530fec038835906560e241d183b90ab607cc0638b070052001c06cc2a90ccd01c600383530362156c19881af07ee0e2c08480d900e2069a0d7c1af03630e241fb41af800e0d4c443833107ee0e2c0d3c2a904c5067601883ca8313001c199418590e608820b5c0cd05d1059e1e8824482bf21cc0be412b865e0fac05180d1114a0d340e788170b961faa090c0030e5104761e8895682370a4c5ed41058542000a078c037041e049423c40a38132028c078809e82030d2c26a406d813a) (ReplayFast.packedGroup 6 0x86030805b001a0074095802100aa000c02f82a505a600641988a3701ee015c01b866b01b601f4066890480b7017c00c806d00b6043c3ee406d80da01cc00e80030132006411982c500be0a9401080bd11060d140cb407380ae0072036c0190466018400e800304ea073c078406180be007400182750032161402d8587025603442bd881b09462b8202fc0b300410166122801880ab0074198801d00aa000c13a80190106017c0ad845308fa016432f879680b300340108055003a21cc04c8059062e04a40bd819305a609cc56987dd1696101c543405f803a01540108129018e0334335827b015206da02cc01d00b60064197810f0fc501560128019003a1524030871f0532016402a808080b30064012854900c21c7c14c805f00b2008416980250032152401b8723003a1c440f383d112ae018e0f881ef0db5018601280190a9200dc02c8723003a01841508711050e079c0f9895680c3007401280190a920204149805480bf009400c8549006e0164391801d00be1c7c14b80810e2201ac0f388fd169207c449f405f804a00642a48037003a017c04c812b00d9017e5db894480b30cbc00e4025804a0344501805880bb0a6400c4059803a02640958025803a0cc43dc800d00b2007401080250cd61f941a4858700ba0a840f18019050e100202ec7970d8e2dfa02cc0250042016c335805901321bbc0734059804a016400e833b00ad016e198801c80b319a400587dc804b007419884cf0fc9007600e8099017e009200ec05b004a067426f84a500b2056c063801d0ce21c8202dc05d004a067426f84ad0f6a072c1a382f709ba0e94422867100b50176012867100b21c9202dc059004a152425a808080b3009405f805b0131013e1a68ac08083073c00c4025811a002c02c802100de00840128727049219bc0038bad0082017a012c04f013221cc012404f80420fac03740258cde1b4c0cc881e8043027c0128021009e041c012809f0042013c02e8549065e011c2358588804f074400c402580320094013806700c21efc14388b680c3009c03383e1053a047c5a74027804e009430583e1053a0f2426f84a50656232c3024027804a0624010402580c200942fb8287065e07cc30381e714e200dc08e402586620cbc02e802500e6018401080dd07160f4c0be839910ce091c0bc4025804a018c01388730131009e459802680c7018402e817d006e250a012c28700e6008403082cf00ce00dc1978013038201e4031802506621ee4068894d03f2247203cc0670396253402b402780e6017403c8027050e1c42013c4bb00ba00841678061006e250c23d802700f6018c012892101a2033439080d70c75009e0068401004d01e6033806100ba021c388407380ea019c0308331006e240c19782930f2e17d43cc405580aa01b6198872080c3017401082a100ea0d7c1e881bf11fa208c2208a588043018430180fd00410186010833100c203d42c2406180da0264459806080db008419883eb0256028c30287dd1192161a030c05d00420cc43908a2f0e3d008602e80210e4e01742e880610e49008601086030fc21f7c030c0610339008603980c7004201b2039c0c900e601b6308806d071a1f9c1a387f080e7032405c806d8656027403980990fe20be4058806c80e70cec3df405d80ba01cc06480c7017e132404c4071823e132202ec05d00f203ca02ec07900ba05ec001801906620cbc43980710b0a15e42c4823f0b0d01c6038801900ce026c0d0803701a223f424d8916813700644e0825904b60704535894503f629ca038c01900e2145401b894480f3017400c8003054209d40bd833100f2161c2b586570a2901e603a803706be23f2039c073018a0232039c0730fce001c308807880e701cc04e84870cdd023e0698b7a80e719bc3058073000e1f9c1a780d302b61144225827108ba1fc40818ae501360e32039c611065621843f3405f80be1fc202ec07300ba06d40f586d080bb01cc02e808d8fce020e087801880e701cc02e80070c22031403cc66f08621e3a039c0bf0132032406380c515f2001c0dc86cf0c5a1b040d1405d800601e4150801904ea01742fb8789066205140e887b880bb000c03c827500ba01cc28a8331015a161c069804680e70174001801904ea01ca02ac0d100a901ce198808280bb000c03c82a1003209d42f586b30ad60174039408380d608e45a18b7d08a6074c23e876a80f300640018275011e020c03c809902560234083c3310b0d023604c812b011a03de19886d0811b0264095808d06621812047c0190f6e17dc46485788107020c04780f700ce03f61988a2f0c0903de19880f5945e161a047c01905b2000c13a815d08a6120457040838032000c13a80798c061b3c2c2806700e7214403e8453080a023a02bc3310f7100fe1018018801b0e7c1d0807300322c1400681d900ae081c10088d0801b0034582807300f204ec07b8892801b2c1400c800d073e0e8445781d9007d01ce1ce83a100e601e61ce83a104c900fe0068825040e22aa006c03f00f20e7c1ce83a1001a036c40e84c10c8a01ce1538836807f0dcc1cf839d0742003406d808303b200fc260803500e501e61cf810d01b601e2041c39f073a0ccc041888101fa0c9c07a889081fb00641cf83a103c1020e00c839d074207fc102820901060a9c46d4083873a))) (q (q (ReplayFast.packedGroup 6 0x1c033804b0662022402f803301f6003c004803a801f000c040800f000e034401a804680d3001c04d83d11439019e00182e10169017e0d6804d0066019c35a80d1006b011401b842d02c100ce16680330069015e047802a806b03b400340338ad20344033834d0979003e5cd84f08013000c0408be9024a11a2001c00700060f440038009000600cc00782a48067002401a807500f6015c4de81f30065015e13680070662036c003832f06e606f444d817301dd00d60038009000602cc152403391fa022c4dd4009800e000c1e88009014601a426940098066001c051819106620d540a88009006900ce03d8007000600cc0de833101b60f341b980070006028c129806d113500ce01980070146000c197833101b606f412b8253079a017c44d837100ad00ce00380a3065e07bc042833101b600cc04a4085800e028c001887304b6041419880db010a0072051c007065e000c1e880a303e60162051c007020a08d2042c0850d2a029c16b8af080d3001c16981930006028c03481408147001c00183d10215027e0f88058812301ac42d8090813b04dc003409b944e28b4043892280f70cbc003406f952e2a6c043895e802f001c16982cf002d01361988006805300a400ac007059e0a8419783310072091c1c580148053001c16782a104ce01ec25d838b065e005609080eb1565001e014832b003a01340028333000e01bc00a8301006e2582026c04d0665007e00f801c810b245c4ea80851349004e00982db09d9006600c893d0116298a00cc01900fe24fa04cc051127d024e23681aa80e3209c225401f80e229da007c099001e02cc0498007013e000c00f80db10fa027c0ec8041022902660598093013e01a40014095942e245c0458a1881270414003802880e32a0415889fe80df026c03782d500e100660fb8018811f07f400c408b83fe0062043c201003101fe102801880ef081c00c4037806e006202dc2930031014e0fc801880a3082400c4045850e0062011c1e70031003e022800e80130024011404381ce1eba00bc003016900164398004801715b4320808f0e69001658c83f901de1d2c005801900620fe40028087039a016c232809d002e0be4028807700fe010c1da822d02360c740b5814d029212641ae805280a300c41fc874b00160014043801900a2005a043c09d011603940f980ad05462c5c525405b8e96002c00c8031000a005c066807f010e014610f801c806300740448007006201441ac8363013a005c10887d9098611bc438801880a30fdc04483bf031100d61aa8572801f014401a8151018a0d5405481d9001e0db402d4051806a006400a82ab162e014404f8075006e240a028c19106aa00d458b82ab0802009400a8019018a1434054803712a500d6110803510e6028c00c801505520c0401b8960806b064405e87468053005c5938030802f005c0188029006a0254028834d0126066c5a6801c806300c404c40438062010a00ac03100290276018809c815b00c431240a9806216aa051c031081d027e0188596813700c45d5409580621cea049c0310fad022e01886bc810f00c432e407f806219e203bc0310db901c601887da80df00c440340518062205201ac031006a0314028861f016602f443f88050f661e6c0dd810080a301dc00e4035803a00c434480170132034c0ad845511a600d441c861e806b02cc0188689002e026406988d30c86201200bc0350052005a01ac031002a187c033815d08a612040148815000e201434b87d6805300c4038806f0e7600d40628028806b00c401a807f00a2201203fc00700e101de01888bb002901c6018808b013201c40ad845108922d641fc809c80e300c40dd406f806201bc0388007100901c6018803500e2014602887b280e302c4037c03100de20140188077006200d430f801d0582024c277845d131621cc376406f90e600c401a861f058e1bb40dd84b0806b00c40378035031e1eca037c03100de1ecc01ac031006a2014162801516fa1f5a037c03117761a2401a8805058a01bc42f8098806b001c01880870d120264069815b08aa007415f85d48063036405f803500e200c447987cf07520f1426f8619168a2032038c071006b00d405988f3017e026c285867101a900d603f8095017e00d40ce82c509be23cc04f8b550e5d027e0ce84df083a19c4285407f812a02fc47987fd163e137c26e807f155600d4051809f0e55028e05f88f30ffa0e9409f8b28813f103446682af0039026e00e80cb0339026604c80a30136027a04cc1bb002a1fec00e80990f99026e04d81a5101e053c3e6831b075e0fd204dc0a3015e1fec04d8015003a1fec0b686ef0f59028e2ce86171176007204fc0b30e61026e46982c509660e3204cc28302650226044800302be2aea046c1710031022600c82a10662076419781f305de059a043c3d500c101f603e832f0026021c4b68714810f0cc403ec71b0a8e01f4043871480fb023403e83c300df0224037408d865603841e180810aa601ac2538b4e810f1c643bb819c80fb173c00c870700ce047c56a400d801a056203cc00d0a8101ce006841680db00345794061801a078a02fc00d0185016e0068ac280af003425f4055801a2ae2012c00d07d10086006839a803b00741988021004a1c8401280210a92006401b80550d260074074832f0e45) (ReplayFast.packedGroup 5 0x2e00e800b01460044015804d10fe036c57880688023002c01d80670f8a0afc1a4803c80170b8403d81f3001a00741058057005a023400580130396110c026804680070d6c00880150006013406d803711d2007a001c04d002a0d6c0088317003e066c001401f806e036c006867f019a1f2c0228920802b0d6c0088095145214b2008c35b021a0044026859b000e28bc2c94011809a00541ad800d006e00444a5835101762464068801f0151005601b801501c6013401b835b0336028406880a8802b00341ad80250632008c497833700ba014c0108929002e1f1405f8014804b00341ac822f001a0d6c18b805d008a008401987c507260102010c05b03360202008c037001a008405e80111296018c03080090be1008618b8033128e0c64493401f809a113c50180d10c2a0b94032806b01561eaa008c03700690036044800c80030134000400b817200ac016400184aa005c01c80a5003a002c000823506de0152005c255002e00e4052867b038a01ec00880bd00160dc40124011801a02cc06080bd0041002e12388df0015003e007800d8022013400680c3005e076400f402f80f607ca00fc03f00220bbc02c401180f608d4006803f054a02b40de801f002205540f8817500b2094c036401f81d6050c006c07b0019006642681a90122123407c8092801b01340068227016e027c00c8234801b007c02680ef037a226c006850d017e02d2006c0ef11360dcc01f80b1037a016400681f0803f028c00cc03f05de007c00c807b006207bc017893f018a24ea017c031006e022c0178a5e803300fc00f8019037a02c4039403f80f600fc00f837300a2013403d8085071602b40f9806f01de02741238017070a037c44d405180f601441b9803f003d014604280ad183a2c0c34d403f807e01dc0f7809914e100fe03f803f00a224f203fca6900fe250a03bc08f0116250a037c06f127e01dc531406f80a6021c49e405780de015c028808f128d01be4a48a89010e2a3202bc94b01162a2a016c06f005a25640478960805b01440458a9880570b5416d803a8017002c02b8488801700b40158087123d000e001800a818b000c06740478006085a003c047000d030e14b8006817f13ec00340b99132001a017c003005d02d6001815281670f3c00340b1879a001a056c3bd000d02a6001872e8103000c04040a3800602d204dc0030a990256001855081130f44003408587a6001a03ec0030c7901d6001873280cf000c03e406380b60174025405f82c2114421d803701fd010643f80288077001c19887fd0082001c19887fd08860cbc401403580b6252a019c01700c5003e001817c8013)) (q (ReplayFast.packedGroup 3 0x260008013009a0014004800b12da003443e86190006066c038815c801b000400e8061001a100402d8043088a1eaa009c04d000a25b42cf859b088a0072004c001002600140268097001225b4007859e8027000404b800909e6000c008c3ad0a02066c1f9400f80b600dc048400b800225b40058005009a1a0c2cf804300ea029c035814b00bd002e026800f12da002c0cd8003075a006c1f9814b0a02216c294400f809a25b403e8003009202a2005c00b000225b4026844c801700040408003075a0ab2000c005001a005c005825f04c21104000400b801e02b41c8839900f2002c0148391001e02b41cc8079015e) (q (ReplayFast.packedGroup 2 0x114c1eb844908fa09341bd80d1060d0026001800f0b3100060008464800b00043d44003800225b40018081009a001404d807500d60eb40008081003a02a411d815d05f204c2001c00112da001402680130012119400180430ffa0a3c00c87ce800700041d680030016012c02e84350039002e001885b0021) (ReplayFast.packedGroup 1 0x4d00f6000c00080830009000600480270016034400680070002013a006c2c90315002e004802700b601ac0ae825108a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17415 : (runProg 6 (evenMask 217) (s17415,get4 s17415 0) p17415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s17415 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1827,(R (R Z7358 u28 28) u77 77),Z1827,Z1827⟩,Z3326,(R Z5028 u107 107)⟩,⟨⟨(R Z515 u15 15),Z6382,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z2248,(R (R Z7760 u28 28) u111 111),Z2248,Z2248⟩,Z3675,Z5301⟩,⟨⟨Z1023,(R Z6740 u68 68),Z1023,Z1023⟩,(R (R Z2581 u52 52) u58 58),Z3882,(R Z5596 u100 100)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z6911 u75 75) u101 101),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u121 Z2950 121),(R (R Z4874 u76 76) u107 107),(R Z5701 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5980 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1986 7),(R Z7543 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R Z5053 u117 117)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z6472 u101 101),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,Z2280,Z3758,(R Z5444 u100 100)⟩,⟨⟨Z1108,(R Z6802 u68 68),Z1108,Z1108⟩,(R u116 Z2643 116),(R Z4771 u76 76),(R Z5626 u109 109)⟩,⟨⟨(R u29 Z1568 29),Z7082,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4894 u76 76) u117 117),Z5769⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6062 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z2119 121),(R Z7593 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3524,(R Z5243 u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z6558 u28 28) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u62 Z2358 62),Z3803,(R (R Z5473 u107 107) u109 109)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6843 u28 28) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2744 u61 61),(R Z4812 u76 76),(R (R Z5663 u100 100) u107 107)⟩,⟨⟨(R u65 Z1689 65),(R (R Z7134 u28 28) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3057 121),(R Z4958 u109 109),(R (R Z5795 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6248 u77 77),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z2185,(R (R Z7737 u28 28) u95 95),Z2185,Z2185⟩,Z3596,(R Z5279 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6672 u101 101),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2454,Z3860,Z5494⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6878 u68 68) u111 111),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2851,(R (R Z4844 u76 76) u100 100),(R (R Z5681 u100 100) u109 109)⟩,⟨⟨(R Z1763 u102 102),(R Z7220 u75 75),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u126 Z3206 126),(R Z4996 u100 100),(R Z5821 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5856,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1836,Z7508,Z1836,Z1836⟩,Z3341,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z555,(R Z6410 u28 28),Z555,Z555⟩,⟨Z2252,(R Z7777 u95 95),Z2252,Z2252⟩,Z3712,(R Z5308 u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z6753 u68 68) u75 75),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R (R Z2586 u52 52) u58 58),Z4319,Z5611⟩,⟨⟨(R u29 Z1461 29),Z6967,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u121 Z2955 121),(R (R Z4878 u76 76) u109 109),(R (R Z5753 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5990 u28 28) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1993 7),(R Z7553 u101 101),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3430,Z5212⟩,⟨⟨(R u80 Z693 80),(R Z6500 u95 95),(R u80 Z693 80),(R u80 Z693 80)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3763,(R Z5448 u100 100)⟩,⟨⟨Z1119,(R Z6810 u68 68),Z1119,Z1119⟩,Z2658,(R Z4778 u76 76),(R Z5631 u109 109)⟩,⟨⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7091,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z3021 57),(R (R Z4900 u76 76) u117 117),Z5774⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6172 u75 75) u77 77),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z2157 u58 58),Z7613,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3550,(R (R Z5250 u100 100) u109 109)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z6584 u95 95),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R u62 (R u38 Z2365 38) 62),Z3824,(R (R Z5477 u107 107) u117 117)⟩,⟨⟨(R u20 Z1183 20),(R (R Z6851 u68 68) u95 95),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4830 u76 76) u109 109),(R Z5667 u100 100)⟩,⟨⟨(R u65 Z1701 65),Z7147,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4962 u117 117),(R Z5802 u107 107)⟩⟩,⟨⟨⟨Z453,(R (R Z6260 u77 77) u95 95),Z453,Z453⟩,⟨Z2196,(R Z7744 u28 28),Z2196,Z2196⟩,Z3615,(R Z5285 u109 109)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6719 u68 68),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R (R Z2480 u16 16) u64 64),Z3864,Z5501⟩,⟨⟨(R (R Z1364 u25 25) u28 28),Z6888,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4859 u76 76) u107 107),(R (R Z5686 u100 100) u109 109)⟩,⟨⟨Z1787,(R Z7244 u75 75),Z1787,Z1787⟩,(R (R u126 Z3210 126) u128 128),(R Z5001 u100 100),(R Z5827 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5864 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u38 Z1879 38),Z7518,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3378,Z5040⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z6430,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z2256,Z7799,Z2256,Z2256⟩,Z3732,(R Z5434 u107 107)⟩,⟨⟨Z1079,(R (R (R Z6769 u28 28) u68 68) u77 77),Z1079,Z1079⟩,(R u116 Z2599 116),(R Z4741 u76 76),(R (R Z5617 u107 107) u109 109)⟩,⟨⟨(R u126 Z1541 126),(R Z6993 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2959 121),(R Z4883 u76 76),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6004 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z2030,(R Z7578 u28 28),Z2030,Z2030⟩,Z3454,Z5216⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z6524 u111 111),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,Z2310,Z3780,(R Z5464 u107 107)⟩,⟨⟨Z1125,(R Z6818 u68 68),Z1125,Z1125⟩,(R u120 (R u116 Z2703 116) 120),(R Z4800 u76 76),Z5641⟩,⟨⟨(R u80 Z1646 80),Z7103,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u57 Z3031 57),Z4930,Z5781⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6192 u75 75),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z2162 u58 58),Z7639,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3568,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6602,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u126 Z2390 126),Z3835,(R Z5482 u109 109)⟩,⟨⟨(R u120 Z1223 120),(R Z6858 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4834 u76 76) u117 117),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩,⟨⟨Z1726,(R Z7202 u75 75),Z1726,Z1726⟩,(R u116 Z3117 116),(R Z4983 u109 109),(R (R Z5807 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z487 u76 76) u90 90),(R Z6280 u77 77),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z2208,(R Z7750 u28 28),Z2208,Z2208⟩,Z3642,(R Z5291 u109 109)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z6725 u68 68) u101 101),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R (R Z2501 u111 111) u128 128),Z3874,Z5508⟩,⟨⟨(R Z1389 u95 95),Z6893,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u120 (R u116 Z2917 116) 120),(R Z4863 u76 76),(R Z5691 u100 100)⟩,⟨⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z7266 u75 75) u101 101),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R (R Z3232 u61 61) u64 64),(R Z5017 u117 117),(R (R Z5833 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5964 u68 68) u75 75),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u38 Z1930 38),(R Z7526 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3386,Z5046⟩,⟨⟨Z657,(R Z6454 u28 28),Z657,Z657⟩,⟨Z2260,(R Z7827 u111 111),Z2260,Z2260⟩,Z3738,Z5438⟩,⟨⟨(R Z1098 u30 30),(R (R Z6797 u68 68) u95 95),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2632,(R Z4746 u76 76),(R (R Z5621 u107 107) u117 117)⟩,⟨⟨(R u29 Z1554 29),(R Z6997 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u121 Z2963 121),(R Z4889 u76 76),(R Z5763 u109 109)⟩⟩,⟨⟨⟨Z163,(R Z6016 u68 68),Z163,Z163⟩,⟨(R u57 Z2086 57),(R Z7589 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3510,(R Z5238 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z6542 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2348,Z3786,Z5468⟩,⟨⟨(R u7 Z1132 7),(R Z6835 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2735,(R Z4806 u76 76),Z5646⟩,⟨⟨(R u1 Z1668 1),(R Z7129 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z3045 121),Z4953,(R (R Z5790 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z6224 u75 75) u111 111),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z2175,Z7708,Z2175,Z2175⟩,Z3574,Z5271⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6636,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2407,Z3841,Z5489⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z6866 u68 68) u111 111),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2825,(R (R (R Z4840 u76 76) u100 100) u107 107),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨⟨(R (R Z1759 u100 100) u102 102),(R Z7211 u75 75),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z4992 u100 100),(R (R Z5813 u107 107) u117 117)⟩⟩,⟨⟨⟨(R Z491 u90 90),(R Z6362 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z2244,(R (R Z7755 u28 28) u101 101),Z2244,Z2244⟩,Z3653,Z5296⟩,⟨⟨(R u20 Z982 20),(R Z6735 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,(R u57 Z2518 57),Z3878,(R Z5591 u100 100)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R Z6898 u111 111),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,(R u57 Z2940 57),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z5696 u100 100)⟩,⟨⟨Z1820,(R (R Z7322 u28 28) u77 77),Z1820,Z1820⟩,(R (R Z3259 u95 95) u128 128),(R Z5022 u107 107),(R Z5839 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5846,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1829,(R Z7491 u28 28),Z1829,Z1829⟩,Z3333,(R Z5029 u109 109)⟩,⟨⟨(R Z519 u15 15),(R Z6392 u111 111),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z2249,(R (R Z7763 u28 28) u111 111),Z2249,Z2249⟩,Z3707,Z5302⟩,⟨⟨(R u29 Z1032 29),(R Z6744 u68 68),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R (R Z2582 u52 52) u58 58),Z3883,(R Z5597 u100 100)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6912 u75 75),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2951 121),(R (R Z4875 u76 76) u107 107),(R (R Z5703 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5984 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1987 7),Z7547,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,Z5056⟩,⟨⟨(R u80 Z689 80),Z6476,(R u80 Z689 80),(R u80 Z689 80)⟩,(R (R Z2289 u100 100) u107 107),Z3759,(R (R Z5445 u100 100) u107 107)⟩,⟨⟨Z1113,(R (R Z6803 u68 68) u111 111),Z1113,Z1113⟩,(R u116 Z2645 116),(R (R Z4772 u76 76) u100 100),(R Z5627 u109 109)⟩,⟨⟨(R Z1578 u15 15),Z7084,(R Z1578 u15 15),(R Z1578 u15 15)⟩,Z3018,(R Z4896 u76 76),(R Z5770 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z6068 u95 95),Z247,Z247⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7594 u28 28) u111 111),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3530,Z5245⟩,⟨⟨(R u65 Z853 65),(R Z6566 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u62 Z2360 62),Z3805,(R Z5474 u107 107)⟩,⟨⟨(R u7 Z1146 7),(R (R Z6844 u28 28) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2745 u61 61),(R (R Z4826 u76 76) u100 100),(R (R Z5664 u100 100) u109 109)⟩,⟨⟨(R u65 Z1694 65),(R Z7136 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3071,Z4959,(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6252 u77 77),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z2186,(R Z7741 u28 28),Z2186,Z2186⟩,Z3609,(R Z5280 u107 107)⟩,⟨⟨Z917,(R Z6708 u111 111),Z917,Z917⟩,Z2459,Z3861,(R Z5495 u117 117)⟩,⟨⟨Z1341,(R Z6880 u68 68),Z1341,Z1341⟩,(R u120 Z2856 120),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R Z5682 u100 100) u109 109)⟩,⟨⟨(R (R Z1764 u100 100) u102 102),(R (R Z7221 u75 75) u101 101),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u126 Z3207 126),(R Z4997 u100 100),(R Z5823 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5858 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1839 u52 52),(R Z7512 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3351,(R Z5034 u109 109)⟩,⟨⟨Z561,(R Z6412 u28 28),Z561,Z561⟩,⟨Z2253,(R Z7778 u95 95),Z2253,Z2253⟩,Z3713,(R Z5309 u117 117)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,(R u116 Z2589 116),(R Z4734 u76 76),Z5612⟩,⟨⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6978,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2956 121),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5992 u28 28) u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1995 7),Z7557,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3433,(R Z5213 u107 107)⟩,⟨⟨(R Z703 u77 77),Z6502,(R Z703 u77 77),(R Z703 u77 77)⟩,(R (R Z2294 u76 76) u100 100),Z3775,(R Z5449 u100 100)⟩,⟨⟨Z1121,(R Z6811 u68 68),Z1121,Z1121⟩,(R u120 (R u116 Z2693 116) 120),(R Z4779 u76 76),Z5632⟩,⟨⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z7096,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z3022 57),(R Z4903 u76 76),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z6180 u75 75),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z2159 u58 58),Z7614,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3563,(R Z5251 u100 100)⟩,⟨⟨(R u26 Z873 26),(R Z6588 u95 95),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u62 Z2367 62),Z3825,(R Z5479 u107 107)⟩,⟨⟨(R u20 Z1193 20),(R (R Z6852 u68 68) u95 95),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2781 62),(R Z4831 u76 76),(R (R Z5668 u100 100) u117 117)⟩,⟨⟨Z1712,Z7148,Z1712,Z1712⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4965,(R (R Z5803 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u26 Z456 26),(R Z6268 u77 77),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z2198,(R (R Z7745 u28 28) u111 111),Z2198,Z2198⟩,Z3616,(R Z5286 u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z6720 u68 68),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u80 Z2493 80),Z3866,Z5502⟩,⟨⟨(R (R Z1365 u25 25) u28 28),Z6889,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4860 u76 76) u109 109),(R Z5687 u100 100)⟩,⟨⟨Z1790,(R (R Z7253 u28 28) u75 75),Z1790,Z1790⟩,Z3211,(R Z5013 u109 109),(R (R Z5828 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5868,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1897,(R (R Z7522 u28 28) u95 95),Z1897,Z1897⟩,Z3382,Z5041⟩,⟨⟨(R u29 Z609 29),Z6434,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z2257,Z7808,Z2257,Z2257⟩,Z3733,(R Z5435 u109 109)⟩,⟨⟨Z1080,(R Z6794 u68 68),Z1080,Z1080⟩,(R u116 Z2602 116),(R (R Z4742 u76 76) u107 107),(R Z5618 u107 107)⟩,⟨⟨(R u126 Z1542 126),(R Z6994 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2960 121),(R (R Z4885 u76 76) u117 117),(R Z5760 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6008 u68 68) u101 101),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u38 Z2041 38),Z7581,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3456,Z5217⟩,⟨⟨(R u80 Z800 80),(R (R Z6534 u28 28) u95 95),(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z2316 u61 61),Z3782,(R Z5465 u109 109)⟩,⟨⟨Z1126,(R (R Z6829 u28 28) u68 68),Z1126,Z1126⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4801 u76 76) u100 100),Z5642⟩,⟨⟨(R u80 Z1649 80),Z7123,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u57 Z3032 57),Z4931,(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z6194 u28 28) u75 75),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z2164,(R Z7648 u28 28),Z2164,Z2164⟩,Z3569,(R Z5256 u100 100)⟩,⟨⟨(R u26 Z882 26),Z6610,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u126 Z2393 126),Z3837,(R Z5486 u109 109)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6859 u68 68),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u126 (R u120 Z2809 120) 126),(R Z4836 u76 76),(R (R Z5673 u100 100) u107 107)⟩,⟨⟨(R u38 Z1729 38),(R Z7204 u75 75),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R Z3120 u128 128),Z4985,(R Z5809 u107 107)⟩⟩,⟨⟨⟨(R Z488 u76 76),(R (R Z6284 u77 77) u111 111),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z2210,(R (R Z7751 u28 28) u111 111),Z2210,Z2210⟩,Z3645,Z5292⟩,⟨⟨(R u20 Z971 20),(R Z6726 u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2507,Z3875,(R Z5588 u100 100)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),Z6894,(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4864 u76 76) u117 117),(R Z5692 u100 100)⟩,⟨⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z7267 u75 75),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R (R Z3233 u61 61) u64 64),Z5019,(R (R Z5834 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5968 u68 68) u77 77),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u38 Z1931 38),(R Z7527 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3388,Z5049⟩,⟨⟨Z661,(R Z6456 u28 28),Z661,Z661⟩,⟨Z2261,(R Z7843 u111 111),Z2261,Z2261⟩,Z3739,(R Z5439 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z6798 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2634 u52 52),(R Z4749 u76 76),(R Z5623 u107 107)⟩,⟨⟨(R u29 Z1557 29),(R Z7040 u75 75),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u121 Z2964 121),(R (R Z4890 u76 76) u117 117),(R (R Z5764 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6020 u68 68) u111 111),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z2089 57),(R Z7590 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3512,(R Z5239 u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z6546 u28 28) u101 101),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 Z2351 62),Z3787,(R Z5469 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z6839 u28 28) u68 68) u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2740 u61 61),(R Z4807 u76 76),(R Z5648 u117 117)⟩,⟨⟨(R u1 Z1672 1),(R Z7130 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3046 121),(R Z4954 u100 100),(R (R Z5791 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6232 u75 75),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z2177,Z7714,Z2177,Z2177⟩,Z3579,(R Z5273 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6638,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2413,Z3854,(R Z5490 u117 117)⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z6869 u68 68) u101 101),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2836,(R (R (R Z4841 u76 76) u100 100) u109 109),(R (R Z5678 u100 100) u107 107)⟩,⟨⟨(R (R Z1760 u100 100) u102 102),(R Z7216 u75 75),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u126 Z3197 126),(R (R Z4993 u100 100) u107 107),(R Z5816 u107 107)⟩⟩,⟨⟨⟨(R (R Z492 u76 76) u90 90),(R Z6364 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z2245,(R (R (R Z7756 u28 28) u101 101) u111 111),Z2245,Z2245⟩,Z3656,Z5297⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z6737 u68 68),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R u121 Z2541 121),Z3879,(R Z5592 u100 100)⟩,⟨⟨Z1427,Z6900,Z1427,Z1427⟩,(R u57 Z2945 57),(R (R Z4869 u76 76) u107 107),(R Z5697 u100 100)⟩,⟨⟨Z1822,(R Z7328 u77 77),Z1822,Z1822⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),(R Z5023 u107 107),Z5841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5848 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1831,Z7494,Z1831,Z1831⟩,Z3337,(R Z5030 u109 109)⟩,⟨⟨Z548,Z6404,Z548,Z548⟩,⟨Z2250,(R Z7765 u28 28),Z2250,Z2250⟩,Z3708,Z5305⟩,⟨⟨Z1046,(R (R Z6750 u68 68) u75 75),Z1046,Z1046⟩,(R (R Z2584 u52 52) u58 58),Z3886,(R Z5608 u107 107)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),Z6955,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2953 121),(R (R Z4876 u76 76) u109 109),(R (R Z5704 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5986 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1990 7),Z7548,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,Z5209⟩,⟨⟨(R u80 Z690 80),(R Z6484 u111 111),(R u80 Z690 80),(R u80 Z690 80)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3760,(R (R Z5446 u100 100) u109 109)⟩,⟨⟨Z1114,(R (R Z6808 u28 28) u68 68),Z1114,Z1114⟩,(R u116 Z2646 116),(R Z4774 u76 76),(R (R Z5628 u109 109) u117 117)⟩,⟨⟨Z1606,(R Z7085 u28 28),Z1606,Z1606⟩,(R u57 Z3019 57),(R Z4897 u76 76),Z5772⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6108 u77 77),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z2149,Z7605,Z2149,Z2149⟩,Z3531,(R Z5248 u100 100)⟩,⟨⟨Z859,(R Z6576 u95 95),Z859,Z859⟩,(R u62 (R u38 Z2362 38) 62),Z3806,(R Z5475 u107 107)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2772,(R Z4828 u76 76),(R Z5665 u100 100)⟩,⟨⟨(R u65 Z1695 65),Z7145,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4960,(R (R Z5798 u107 107) u117 117)⟩⟩,⟨⟨⟨Z440,(R (R Z6254 u28 28) u77 77),Z440,Z440⟩,⟨Z2187,(R (R Z7742 u28 28) u101 101),Z2187,Z2187⟩,Z3611,(R Z5283 u107 107)⟩,⟨⟨(R u20 Z926 20),(R Z6713 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z2475 u64 64),Z3862,Z5497⟩,⟨⟨Z1358,(R Z6884 u75 75),Z1358,Z1358⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z4847 u76 76) u100 100),(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨⟨Z1765,(R Z7222 u75 75),Z1765,Z1765⟩,(R u126 Z3208 126),(R (R Z4998 u100 100) u117 117),(R (R Z5824 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5859 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1842 u52 52),Z7515,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3353,(R Z5035 u109 109)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z6416 u95 95),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z2254,(R Z7787 u95 95),Z2254,Z2254⟩,Z3715,Z5312⟩,⟨⟨Z1076,(R (R (R Z6755 u68 68) u75 75) u95 95),Z1076,Z1076⟩,(R u116 Z2590 116),(R Z4736 u76 76),(R Z5613 u117 117)⟩,⟨⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6985,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2957 121),(R (R Z4881 u76 76) u109 109),(R Z5755 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5996 u68 68) u95 95),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1996 7),(R Z7561 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3437,(R Z5214 u109 109)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z6508,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,Z2297,Z3776,(R Z5452 u100 100)⟩,⟨⟨Z1123,(R Z6813 u68 68),Z1123,Z1123⟩,(R u116 Z2694 116),(R (R Z4780 u76 76) u117 117),Z5636⟩,⟨⟨Z1643,(R Z7097 u28 28),Z1643,Z1643⟩,(R u57 Z3029 57),Z4927,Z5777⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z6184 u75 75),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z2160 u58 58),Z7623,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3564,(R Z5252 u100 100)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z6592 u95 95) u111 111),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u62 (R u38 Z2368 38) 62),Z3830,(R Z5480 u107 107)⟩,⟨⟨(R u20 Z1194 20),(R Z6856 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4832 u76 76),(R Z5670 u100 100)⟩,⟨⟨(R u38 Z1723 38),(R Z7158 u101 101),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u116 Z3105 116),(R Z4979 u100 100),(R Z5805 u107 107)⟩⟩,⟨⟨⟨(R u26 Z459 26),(R (R Z6272 u77 77) u101 101),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z2202,(R (R Z7748 u28 28) u101 101),Z2202,Z2202⟩,Z3619,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6721 u28 28) u68 68),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u80 Z2495 80),Z3868,(R Z5504 u117 117)⟩,⟨⟨Z1369,Z6890,Z1369,Z1369⟩,(R u120 Z2914 120),(R Z4861 u76 76),(R Z5688 u100 100)⟩,⟨⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R Z7254 u28 28) u75 75) u111 111),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,Z3228,Z5015,(R Z5830 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5871 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u38 Z1925 38),(R Z7523 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3384,(R Z5043 u117 117)⟩,⟨⟨(R Z621 u15 15),(R Z6440 u111 111),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z2258,Z7823,Z2258,Z2258⟩,Z3735,Z5436⟩,⟨⟨Z1082,(R Z6795 u68 68),Z1082,Z1082⟩,Z2611,(R (R Z4743 u76 76) u109 109),(R Z5619 u107 107)⟩,⟨⟨(R u126 Z1546 126),(R (R Z6995 u28 28) u101 101),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2961 121),(R Z4887 u76 76),(R Z5761 u109 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6012 u68 68),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),Z7584,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,Z3501,(R Z5218 u117 117)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z6536 u28 28) u95 95),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,(R Z2318 u61 61),Z3783,Z5466⟩,⟨⟨Z1127,(R Z6832 u68 68),Z1127,Z1127⟩,Z2722,(R Z4803 u76 76),(R Z5643 u117 117)⟩,⟨⟨(R (R Z1654 u95 95) u128 128),Z7124,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u57 Z3033 57),(R Z4933 u117 117),Z5788⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6200 u75 75) u95 95),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z2171,(R Z7693 u28 28),Z2171,Z2171⟩,Z3570,(R Z5257 u100 100)⟩,⟨⟨Z897,Z6614,Z897,Z897⟩,Z2402,Z3839,(R Z5487 u109 109)⟩,⟨⟨(R u121 Z1276 121),(R Z6864 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 (R u120 Z2813 120) 126),(R Z4837 u76 76),(R (R Z5674 u100 100) u107 107)⟩,⟨⟨Z1746,(R (R Z7205 u28 28) u75 75),Z1746,Z1746⟩,(R u126 (R u121 Z3151 121) 126),Z4986,(R Z5810 u107 107)⟩⟩,⟨⟨⟨(R (R Z489 u76 76) u90 90),(R Z6292 u77 77),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z2242,(R Z7753 u28 28),Z2242,Z2242⟩,Z3647,Z5293⟩,⟨⟨(R u20 Z973 20),(R Z6727 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u57 Z2509 57),Z3876,(R (R Z5589 u100 100) u107 107)⟩,⟨⟨(R Z1391 u75 75),(R Z6895 u101 101),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R (R u120 Z2928 120) u128 128),(R Z4866 u76 76),(R Z5693 u100 100)⟩,⟨⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z7278 u75 75) u101 101),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R (R Z3234 u61 61) u64 64),Z5020,(R Z5837 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5974 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u38 Z1937 38),(R (R Z7528 u28 28) u111 111),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3390,Z5050⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z6460 u95 95),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z2262,Z3754,Z5441⟩,⟨⟨Z1103,(R Z6799 u68 68),Z1103,Z1103⟩,(R Z2635 u52 52),(R Z4750 u76 76),(R Z5624 u107 107)⟩,⟨⟨Z1560,(R (R Z7043 u28 28) u75 75),Z1560,Z1560⟩,(R u126 (R u121 Z2992 121) 126),(R Z4892 u76 76),(R Z5766 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6028 u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z2095 57),(R (R Z7591 u28 28) u101 101),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519,Z5241⟩,⟨⟨(R u65 Z843 65),(R Z6550 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 Z2354 62),Z3789,Z5471⟩,⟨⟨(R u7 Z1141 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2741 u61 61),(R Z4808 u76 76),(R Z5649 u117 117)⟩,⟨⟨(R u1 Z1677 1),(R Z7132 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z3048 121),Z4956,(R (R (R Z5792 u107 107) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z6240 u77 77),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z2180,Z7723,Z2180,Z2180⟩,Z3589,Z5275⟩,⟨⟨(R Z913 u84 84),(R Z6644 u111 111),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2425 u15 15),Z3858,Z5492⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6874 u68 68),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2837,(R (R Z4842 u76 76) u100 100),(R (R Z5679 u100 100) u107 107)⟩,⟨⟨(R (R Z1761 u100 100) u102 102),(R (R Z7217 u28 28) u75 75),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u126 Z3198 126),(R (R Z4994 u100 100) u109 109),(R Z5817 u109 109)⟩⟩,⟨⟨⟨Z503,(R Z6368 u95 95),Z503,Z503⟩,⟨Z2246,(R (R Z7758 u28 28) u101 101),Z2246,Z2246⟩,Z3658,Z5298⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z6738 u28 28) u68 68),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,(R u121 Z2542 121),Z3880,(R Z5593 u100 100)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6904 u75 75),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z4870 u76 76) u107 107),(R (R Z5698 u100 100) u117 117)⟩,⟨⟨Z1823,(R (R Z7355 u28 28) u77 77),Z1823,Z1823⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z5025 u107 107) u117 117),Z5842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5852,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1833,Z7497,Z1833,Z1833⟩,Z3339,(R Z5031 u109 109)⟩,⟨⟨Z550,Z6408,Z550,Z550⟩,⟨Z2251,(R (R Z7767 u28 28) u111 111),Z2251,Z2251⟩,Z3710,Z5306⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z6751 u68 68) u75 75),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,(R Z2585 u58 58),(R (R Z4035 u76 76) u117 117),Z5610⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6961 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2954 121),(R (R Z4877 u76 76) u109 109),(R Z5707 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5988 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1992 7),(R Z7549 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R Z5210 u100 100)⟩,⟨⟨(R u80 Z692 80),Z6492,(R u80 Z692 80),(R u80 Z692 80)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3762,(R Z5447 u100 100)⟩,⟨⟨Z1116,(R (R Z6809 u68 68) u95 95),Z1116,Z1116⟩,(R u116 Z2649 116),(R (R Z4775 u76 76) u107 107),(R Z5630 u109 109)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7087,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3020 57),(R (R Z4899 u76 76) u117 117),Z5773⟩⟩,⟨⟨⟨Z268,(R Z6130 u28 28),Z268,Z268⟩,⟨Z2151,Z7608,Z2151,Z2151⟩,Z3534,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z864,(R (R Z6580 u95 95) u101 101),Z864,Z864⟩,(R u62 Z2364 62),Z3823,(R Z5476 u107 107)⟩,⟨⟨Z1182,(R (R Z6849 u68 68) u95 95),Z1182,Z1182⟩,(R u62 Z2777 62),(R (R Z4829 u76 76) u107 107),(R Z5666 u100 100)⟩,⟨⟨(R u65 Z1700 65),(R Z7146 u101 101),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4961,(R Z5800 u107 107)⟩⟩,⟨⟨⟨(R u26 Z452 26),(R (R Z6256 u28 28) u77 77),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z2188,(R Z7743 u28 28),Z2188,Z2188⟩,Z3613,(R Z5284 u107 107)⟩,⟨⟨Z943,(R Z6717 u68 68),Z943,Z943⟩,(R (R Z2477 u16 16) u64 64),Z3863,Z5498⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z6885 u77 77),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4848 u76 76) u100 100),(R (R Z5685 u100 100) u109 109)⟩,⟨⟨Z1773,(R Z7223 u75 75),Z1773,Z1773⟩,(R u126 Z3209 126),(R Z5000 u100 100),(R Z5826 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1844 u52 52),(R Z7516 u101 101),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3375,Z5036⟩,⟨⟨(R Z570 u28 28),(R Z6428 u101 101),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z2255,Z7798,Z2255,Z2255⟩,Z3716,(R Z5431 u100 100)⟩,⟨⟨Z1077,(R (R Z6760 u68 68) u75 75),Z1077,Z1077⟩,(R u116 Z2598 116),(R (R Z4739 u76 76) u100 100),Z5615⟩,⟨⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6988,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u121 Z2958 121),(R (R Z4882 u76 76) u109 109),(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6000 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1997 7),Z7563,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,Z5215⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z6518,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,Z2299,Z3778,(R Z5453 u100 100)⟩,⟨⟨Z1124,(R Z6814 u68 68),Z1124,Z1124⟩,(R u120 (R u116 Z2697 116) 120),(R Z4782 u76 76),(R Z5639 u117 117)⟩,⟨⟨(R u80 Z1644 80),Z7100,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u57 Z3030 57),(R Z4929 u109 109),Z5778⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z6188 u75 75),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z2161 u58 58),Z7636,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3566,(R Z5253 u100 100)⟩,⟨⟨(R u20 Z877 20),(R Z6600 u95 95),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u126 Z2386 126),Z3833,(R Z5481 u109 109)⟩,⟨⟨(R Z1206 u56 56),(R (R Z6857 u68 68) u101 101),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2790 62),(R Z4833 u76 76),(R Z5671 u100 100)⟩,⟨⟨(R u38 Z1724 38),Z7163,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u116 Z3106 116),(R Z4982 u107 107),(R Z5806 u107 107)⟩⟩,⟨⟨⟨Z462,(R Z6276 u77 77),Z462,Z462⟩,⟨Z2207,(R Z7749 u28 28),Z2207,Z2207⟩,Z3620,(R Z5290 u109 109)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6723 u68 68),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u80 Z2498 80),Z3873,(R Z5505 u117 117)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z6892 u95 95),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4862 u76 76),(R (R Z5689 u100 100) u117 117)⟩,⟨⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R Z7256 u28 28) u75 75),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,Z3231,Z5016,(R Z5831 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5956 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u38 Z1928 38),(R Z7524 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3385,Z5045⟩,⟨⟨Z652,Z6452,Z652,Z652⟩,⟨Z2259,(R Z7824 u111 111),Z2259,Z2259⟩,Z3737,Z5437⟩,⟨⟨Z1088,(R (R Z6796 u28 28) u68 68),Z1088,Z1088⟩,Z2613,(R Z4745 u76 76),(R Z5620 u107 107)⟩,⟨⟨(R (R Z1547 u90 90) u93 93),(R Z6996 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u121 Z2962 121),(R Z4888 u76 76),(R Z5762 u109 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6014 u68 68),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z2083,(R (R Z7588 u28 28) u95 95),Z2083,Z2083⟩,Z3509,Z5220⟩,⟨⟨Z811,(R Z6538 u28 28),Z811,Z811⟩,(R Z2320 u61 61),Z3784,Z5467⟩,⟨⟨Z1128,(R Z6834 u68 68),Z1128,Z1128⟩,Z2731,(R (R Z4804 u76 76) u107 107),Z5645⟩,⟨⟨(R u1 Z1663 1),(R (R Z7128 u28 28) u95 95),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3034 57),Z4935,(R (R Z5789 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6212 u75 75) u101 101),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z2173,Z7705,Z2173,Z2173⟩,Z3572,(R Z5268 u107 107)⟩,⟨⟨Z909,Z6634,Z909,Z909⟩,Z2404,Z3840,Z5488⟩,⟨⟨(R u121 Z1277 121),(R Z6865 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2816 126),(R (R Z4839 u76 76) u100 100),(R (R Z5675 u100 100) u107 107)⟩,⟨⟨Z1758,(R (R Z7209 u75 75) u101 101),Z1758,Z1758⟩,(R u62 Z3191 62),(R Z4987 u117 117),(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z490 u76 76) u90 90),Z6360,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z2243,(R (R Z7754 u28 28) u101 101),Z2243,Z2243⟩,Z3651,(R Z5294 u117 117)⟩,⟨⟨(R u20 Z976 20),(R Z6734 u68 68),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u57 Z2512 57),Z3877,(R (R Z5590 u100 100) u109 109)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),Z6896,(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u57 Z2939 57),(R Z4867 u76 76),(R (R Z5694 u100 100) u117 117)⟩,⟨⟨Z1819,(R Z7316 u77 77),Z1819,Z1819⟩,(R (R Z3258 u111 111) u128 128),(R (R Z5021 u107 107) u109 109),Z5838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5976 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u38 Z1945 38),(R Z7535 u95 95),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z3417,(R Z5052 u117 117)⟩,⟨⟨(R Z677 u30 30),Z6468,(R Z677 u30 30),(R Z677 u30 30)⟩,Z2265,Z3756,Z5442⟩,⟨⟨Z1105,(R Z6801 u68 68),Z1105,Z1105⟩,(R Z2637 u52 52),(R Z4769 u76 76),(R Z5625 u109 109)⟩,⟨⟨(R u29 Z1566 29),(R (R Z7044 u75 75) u95 95),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4893 u76 76),Z5768⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z2117 121),(R Z7592 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3521,Z5242⟩,⟨⟨(R u65 Z849 65),(R Z6554 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 (R u38 Z2356 38) 62),Z3801,Z5472⟩,⟨⟨(R u7 Z1143 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2743 u61 61),(R (R Z4809 u76 76) u117 117),Z5652⟩,⟨⟨(R u1 Z1678 1),(R Z7133 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z3055 121),(R Z4957 u107 107),(R (R Z5794 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6244 u77 77),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z2183,(R (R Z7734 u28 28) u95 95),Z2183,Z2183⟩,Z3591,(R Z5278 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6664 u101 101) u111 111),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2427 u15 15),Z3859,Z5493⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z6875 u68 68) u111 111),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z2850 u56 56),(R (R Z4843 u76 76) u100 100),(R (R Z5680 u100 100) u109 109)⟩,⟨⟨(R Z1762 u100 100),(R Z7219 u75 75),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z3204 126),(R Z4995 u100 100),(R (R Z5819 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z514 u15 15),Z6370,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z2247,(R Z7759 u28 28),Z2247,Z2247⟩,Z3663,(R Z5299 u117 117)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z6739 u68 68) u95 95),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,Z2560,Z3881,(R (R Z5594 u100 100) u117 117)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z6909 u75 75),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2949 121),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z5700 u100 100)⟩,⟨⟨Z1825,(R (R Z7357 u28 28) u77 77),Z1825,Z1825⟩,Z3323,(R Z5027 u107 107),(R Z5843 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17415 ok17415)
