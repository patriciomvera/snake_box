import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37731 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060122648) (lf 101166881308680) (lf 155653)) (node (lf 125355399856260) (lf 100061598367768) (lf 1044931881713664038) (lf 125355399856260)) (node (lf 58829979607107) (lf 8412634126500250615852) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 1117015860944044122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1663115) (lf 7113867275) (lf 7969759128750899150860) (lf 1663115)) (node (lf 8707709976289488486564) (lf 1026906483658653724) (lf 12348604484) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 6040502324) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 1130525561656688652) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 864793387331960843) (lf 1044919786011836438) (lf 1220629)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 125356540198966) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440941) (lf 1130522264866586662) (lf 3440941) (lf 3440941))) (node (node (lf 12684861581) (lf 1117015861950873696) (lf 7969759136447480545306) (lf 12684861581)) (node (lf 106115691421881) (lf 6040502312) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365787996326) (lf 9150503904843137646664) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539291) (lf 138004683096174) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138823) (lf 9060433944) (lf 104458302767112) (lf 1138823)) (node (lf 126456052375686) (lf 109957203165208) (lf 972868784883269670) (lf 126456052375686)) (node (lf 59928820162629) (lf 1008900881645305900) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147479) (lf 1117015860944126048) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 936825693676290060) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 85767947190300) (lf 999913478834339920) (lf 26941189365801)) (node (lf 52232775721031) (lf 125351439925300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 1130494776001740822) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 900825487650652224) (lf 828755799991205910) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 1026915279751708712) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321425) (lf 8265060181606887161914) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 138001058758704) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 16643981323) (lf 747687702794911780) (lf 14966579355)) (node (lf 1597507) (lf 1117018059967332392) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 1035937872572366920) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424615) (lf 81368558239752) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 837755301926486044) (lf 127557308121096) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 126450683002904) (lf 93463186538538) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1026920777309929524) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 16845283398) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 109955995041803) (lf 7453160227091591118868) (lf 1695879)) (node (lf 12886352016) (lf 8264979100320919928860) (lf 972891874627551300) (lf 12886352016)) (node (lf 66526963769417) (lf 7527136373262611120182) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 138001058578458) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 112156226453515) (lf 855766397270605846) (lf 1269787)) (node (lf 9224227824150620029082) (lf 837769590141796392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 126456320278586) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 138003206307928) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 105557411561496) (lf 1044931881579446308) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1116987273641361452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 8486511192379956658252) (lf 15906676909) (lf 15906676909)) (node (lf 3539313) (lf 792718200033984520) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 105562176487464) (lf 8781325796003048243212) (lf 1368199)) (node (lf 11068532859376786292748) (lf 125351439925272) (lf 972874282441408560) (lf 11068532859376786292748)) (node (lf 1712209) (lf 12885426228) (lf 1712209) (lf 1712209)) (node (lf 1007709) (lf 138002668584968) (lf 1007709) (lf 1007709))) (node (node (lf 1204243) (lf 837769590141796363) (lf 81368558632980) (lf 1204243)) (node (lf 1387172460461703204) (lf 918820093004709916) (lf 1071975465952673862) (lf 1387172460461703204)) (node (lf 104576584825608357357961290) (lf 1008906378532274230) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 137999715713060) (lf 3490077) (lf 3490077))) (node (node (lf 837756402579759242) (lf 704519) (lf 8781650060673777647638) (lf 837756402579759242)) (node (lf 11732412989545260630046) (lf 900825483422728232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029808365639) (lf 105560230543424) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 138003608223814) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 1116987273641295896) (lf 1071946878650204196) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 102266124582956) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 1026943867054456918) (lf 7449747505) (lf 7449747505)) (node (lf 3375485) (lf 972867685371379720) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 102263641554968) (lf 936845484885409800) (lf 155659)) (node (lf 30239724216359) (lf 100062672109592) (lf 909828290939273254) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 1008900880974135340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 126450951569498) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 1105960) (lf 7674638245168773726220) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 6715389547731715719196) (lf 122058139484228) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 7114244148) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 1130493676355878932) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029701) (lf 102260353220619) (lf 7969732112650693017622) (lf 29138736029701)) (node (lf 135802102669479) (lf 126454307012636) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269275294) (lf 136351656640566) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 1130534359494672422) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 125351439925259) (lf 972878684917268506) (lf 2080595991)) (node (lf 12953575609) (lf 704552) (lf 12953575609) (lf 12953575609)) (node (lf 136904835915977) (lf 109958277021768) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 792710503452475400) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 125353386082328) (lf 114354578554888) (lf 1204363)) (node (lf 26940786663433) (lf 1117002666804314136) (lf 999890383050162214) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 1026915280154820652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986667575) (lf 126459138850916) (lf 7986667575) (lf 7986667575))) (node (node (lf 253959) (lf 1008900883859898412) (lf 7674755338759085572108) (lf 253959)) (node (lf 35737416605737) (lf 10469408796) (lf 1071975470918910040) (lf 35737416605737)) (node (lf 65427317907527) (lf 868404) (lf 65427317907527) (lf 65427317907527)) (node (lf 3244301) (lf 1130507970141470742) (lf 3244301) (lf 3244301))) (node (node (lf 86871553228934) (lf 12885426187) (lf 828759098526138390) (lf 86871553228934)) (node (lf 1531963) (lf 100059182432296) (lf 1531963) (lf 1531963)) (node (lf 17248821465) (lf 112162668904506) (lf 17248821465) (lf 17248821465)) (node (lf 3244351) (lf 1130514568956166192) (lf 3244351) (lf 3244351))) (node (node (lf 12953313437) (lf 819740897712504856) (lf 828755800930730020) (lf 12953313437)) (node (lf 5033746499) (lf 868392) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 136352864600136) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 738672804676943880) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 85767946993675) (lf 127558247759880) (lf 4630683653)) (node (lf 94569476931722) (lf 123151745499160) (lf 1071984266072408106) (lf 94569476931722)) (node (lf 6375989323) (lf 12214255668) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 137998641561608) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 9060401204) (lf 6125057704176870785044) (lf 1140957193)) (node (lf 3557187619) (lf 864776896402423836) (lf 127557845057604) (lf 3557187619)) (node (lf 12691792317210438467608) (lf 7527172402059630149686) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326231) (lf 1130514567479771162) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 13690830859) (lf 909809593067536406) (lf 50031738740763)) (node (lf 12953559227) (lf 100061598367784) (lf 12953559227) (lf 12953559227)) (node (lf 55531981545509) (lf 900825485704495168) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 138001460543550) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 125351036780568) (lf 972878685588357156) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 7527091331768779194412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 1026932872340865100) (lf 7449960551) (lf 7449960551)) (node (lf 3473779) (lf 84667093172232) (lf 3473779) (lf 3473779)))) (node (node (node (lf 40134926082057) (lf 112155286634507) (lf 693631313126834188) (lf 40134926082057)) (node (lf 97318390292621) (lf 136347495776280) (lf 999895880608301104) (lf 97318390292621)) (node (lf 5436448841) (lf 1008916274136809524) (lf 5436448841) (lf 5436448841)) (node (lf 2056429) (lf 138004682096648) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 100064618528822) (lf 127553281507348) (lf 5570207763)) (node (lf 1499191) (lf 1026906483659030556) (lf 8191327257303536304202) (lf 1499191)) (node (lf 6510321755) (lf 1116992771199778870) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 1130525563267301412) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 123154631229530) (lf 828752501724708890) (lf 15944730714125)) (node (lf 864796144299327646) (lf 1026926274868150312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 65428391780391) (lf 123158187999296) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342673) (lf 1130525565817438282) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 109955995041816) (lf 8191327236412815376420) (lf 29140078370853)) (node (lf 12101460473106039095304) (lf 8412580083304722071596) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1657385143260282928) (lf 15033172054) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 3473789) (lf 792724797103849480) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 105557411430411) (lf 12348588040) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1026922976333217816) (lf 127555698212902) (lf 88858040197222780681601030)) (node (lf 112163810721930) (lf 1116987273641639980) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859795) (lf 16643981402) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 94567328546860) (lf 8781442889593360089100) (lf 95118293049477)) (node (lf 7449485359) (lf 774704903854850076) (lf 118759604551750) (lf 7449485359)) (node (lf 1728707) (lf 7114276916) (lf 1728707) (lf 1728707)) (node (lf 3326211) (lf 138001058529300) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 102263910252602) (lf 6494001593950499291158) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 819749693805658152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051153) (lf 864793390150582330) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424565) (lf 138000118349866) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 15436144742) (lf 936833390257684506) (lf 6375596055)) (node (lf 106115557171377) (lf 7114276904) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108541542600) (lf 1117002666804461640) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 936825693675814920) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 1105944) (lf 114354578571272) (lf 1597587)) (node (lf 1333091880732491784) (lf 1008918473160097816) (lf 8191291208715307974694) (lf 1333091880732491784)) (node (lf 130306155323533) (lf 1116987273641803820) (lf 130306155323533) (lf 130306155323533)) (node (lf 136356019617974) (lf 15435907174) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 8781650055176219508748) (lf 81605370723245044590002182)) (node (lf 4362477609) (lf 819740900128636956) (lf 972881979022819390) (lf 4362477609)) (node (lf 103367511405016791359471638) (lf 7527109351664846848054) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 1130517865746268182) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 109960491647048) (lf 855785094336987158) (lf 13745439023113)) (node (lf 32439015923739) (lf 112155286732840) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 1116994970223034426) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 138004279984176) (lf 3408193) (lf 3408193))) (node (node (lf 15100780689) (lf 918820090991050776) (lf 1044928583044513828) (lf 15100780689)) (node (lf 97322144410151951708749891) (lf 864785690750517292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315742765) (lf 1035940071327055948) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 82467935666184) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 6051207673089068548108) (lf 11074183301)) (node (lf 1417261) (lf 136347495645208) (lf 936849889374634032) (lf 1417261)) (node (lf 7449862223) (lf 12482723892) (lf 7449862223) (lf 7449862223)) (node (lf 1121531562716496056) (lf 137999849668616) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5435957257) (lf 9328869428) (lf 6494001592850987663380) (lf 5435957257)) (node (lf 3691405331) (lf 8265042150715703230492) (lf 972888576092618822) (lf 3691405331)) (node (lf 136904298930377) (lf 109963377180726) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 138004279803930) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 9328869462) (lf 972859988790263830) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 100062672109608) (lf 12953559197) (lf 12953559197)) (node (lf 128108474425509) (lf 918839884214009920) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 138004280098878) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 94561490010136) (lf 90164651655204) (lf 11208532131)) (node (lf 1646665) (lf 819749697295401004) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 1117004865827848268) (lf 16040902862) (lf 16040902862)) (node (lf 3408249) (lf 765702099425329160) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 123154362794024) (lf 7674584201973245181964) (lf 1138699)) (node (lf 130303739125901) (lf 85765396955164) (lf 8191291214212866113584) (lf 130303739125901)) (node (lf 114912858317001) (lf 13422362676) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941693) (lf 1130494775330652172) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 6051225692985136201750) (lf 10403094675)) (node (lf 34638307581975) (lf 1026906483659063324) (lf 1044953874765119568) (lf 34638307581975)) (node (lf 6510321693) (lf 12214550582) (lf 6510321693) (lf 6510321693)) (node (lf 3408169) (lf 1130496976098770982) (lf 3408169) (lf 3408169))) (node (node (lf 1279072873654419468) (lf 9329000538) (lf 7969741122048971030554) (lf 1279072873654419468)) (node (lf 105015844192414) (lf 13422362664) (lf 105015844192414) (lf 105015844192414)) (node (lf 13208400238163494748198) (lf 12885770304) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424599) (lf 1130525566220091472) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275589) (lf 123151745187864) (lf 1071984265669754916) (lf 55528894275589)) (node (lf 15570960585) (lf 7527172396562072010796) (lf 15570960585) (lf 15570960585)) (node (lf 974947) (lf 15301640278) (lf 974947) (lf 974947)) (node (lf 9060024331) (lf 936839987327189000) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1138821) (lf 9060401176) (lf 118759604551688) (lf 1138821)) (node (lf 127005875298467) (lf 105558888153112) (lf 1044939578295173158) (lf 127005875298467)) (node (lf 51132727140427) (lf 94565114265644) (lf 51132727140427) (lf 51132727140427)) (node (lf 991349) (lf 125359358771296) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 837764098019508268) (lf 76970512121868) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 9150359765465805717532) (lf 936859785516154954) (lf 4228243495)) (node (lf 14497235092) (lf 123152416636980) (lf 14497235092) (lf 14497235092)) (node (lf 3383707) (lf 1130517865612050452) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 1116994971498381370) (lf 7969741119849947774998) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 918828887084204072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348688) (lf 8486403096093294919738) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 1130525563669954602) (lf 3359031) (lf 3359031))) (node (node (lf 1564831) (lf 1106026) (lf 8781650062872800903194) (lf 1564831)) (node (lf 141300197695665) (lf 1117015860944044072) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030211084331) (lf 1008916274808094792) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 747678904554258440) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 85771235524636) (lf 936859778536783880) (lf 872488965)) (node (lf 58827831877675) (lf 13690830872) (lf 7674638261661448142890) (lf 58827831877675)) (node (lf 129756131049612) (lf 900819985864507444) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583256) (lf 137999850315814) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 102258474123275) (lf 6124994653782087483412) (lf 1695889)) (node (lf 105564995944592) (lf 7379535384781250838556) (lf 118753161953348) (lf 105564995944592)) (node (lf 53332287348761) (lf 8486340043499488362550) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 1130493676758532122) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262868) (lf 109960223342664) (lf 936849887629803542) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 125351036878888) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 12482986042) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 138002266783818) (lf 3522881) (lf 3522881))) (node (node (lf 123155906789520) (lf 10469212184) (lf 7453277329477995986980) (lf 123155906789520)) (node (lf 55530236715075) (lf 94564040212524) (lf 55530236715075) (lf 55530236715075)) (node (lf 7315693645) (lf 1035940071327088716) (lf 7315693645) (lf 7315693645)) (node (lf 3408241) (lf 999881586956746760) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 9328558120) (lf 7453160222693544607756) (lf 188423)) (node (lf 26941055082509) (lf 123152416636952) (lf 1071957878195994672) (lf 26941055082509)) (node (lf 14966972619) (lf 1008911876090232884) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 138001460477960) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 126453166161972) (lf 7969786154746709934100) (lf 14026940557)) (node (lf 12550824099) (lf 918820091662532636) (lf 127557308121158) (lf 12550824099)) (node (lf 51133398212635) (lf 918834386655871030) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293467) (lf 792723702625468452) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 126450683002891) (lf 7969930271034297679894) (lf 102814874558611)) (node (lf 34638576148527) (lf 102260621656104) (lf 34638576148527) (lf 34638576148527)) (node (lf 127558718603428) (lf 1035933474257289280) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195211) (lf 138003608223812) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 94563771711512) (lf 1071946878650187812) (lf 12013854883)) (node (lf 48933703852103) (lf 837764094731173932) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 125351037190230) (lf 16040902862) (lf 16040902862)) (node (lf 3506553) (lf 90164517175304) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 126452897726504) (lf 8781388846397831544844) (lf 614411)) (node (lf 130304007577741) (lf 918820090991149084) (lf 936853188446388286) (lf 130304007577741)) (node (lf 114912724066449) (lf 1035940071326974004) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 1130507969470382092) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 100062672109579) (lf 7010456384819777716246) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 10469720092) (lf 1044957173836922968) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 9150593966940080570422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 137999849914406) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 1026943869403299936) (lf 765696603612069914) (lf 86322065875085)) (node (lf 21475369022) (lf 1035940071326973992) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365787996386) (lf 8265060189303468556360) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391835) (lf 1130525566756962392) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 426008) (lf 828759099599880230) (lf 125905692565637)) (node (lf 1663051) (lf 900814490588217388) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 136347495776342) (lf 1007667) (lf 1007667)) (node (lf 9060024344) (lf 792726996127137800) (lf 9060024344) (lf 9060024344)))))) (node (node (node (node (node (lf 286725) (lf 9328558104) (lf 96761587040264) (lf 286725)) (node (lf 1026915284114751620) (lf 1008906378532012056) (lf 855785095410728998) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 918828889097732140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 15033172058) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 9329000488) (lf 8191120057635816423436) (lf 1155085)) (node (lf 8707655931444491223180) (lf 85769020833820) (lf 111063023042628) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 123151745466420) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3219847) (lf 1130534357749841932) (lf 3219847) (lf 3219847))) (node (node (lf 29138736029715) (lf 900822184887795723) (lf 6125057705276382412822) (lf 29138736029715)) (node (lf 105015777091751) (lf 123155772080156) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212558) (lf 9150620988537844842550) (lf 15034212558) (lf 15034212558)) (node (lf 3457325) (lf 1130525563401519142) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 15033491552) (lf 828759098794573850) (lf 103914386137229)) (node (lf 106115691421873) (lf 123151745466408) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846502) (lf 112163608428616) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 738667307118723080) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 6039994379) (lf 999903577189629960) (lf 1204359)) (node (lf 1035927981061849222) (lf 1008916274136809496) (lf 999890383050145830) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 15033253984) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 94567060389932) (lf 972854491232124940) (lf 253969)) (node (lf 35737416622121) (lf 1008892084880834588) (lf 127557308973136) (lf 35737416622121)) (node (lf 52232775720983) (lf 1117018059967332404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1130496975025029142) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 918839882200645643) (lf 7969759134248457289750) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 1035922479140667432) (lf 16644513974) (lf 16644513974)) (node (lf 17248821471) (lf 8412634134196832010298) (lf 17248821471) (lf 17248821471)) (node (lf 3506491) (lf 1130507971886301232) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 16644137080) (lf 7674593222366639472676) (lf 12819095703)) (node (lf 4765294659) (lf 15301640232) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 126457259802696) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 936830091722391560) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 900805696709787676) (lf 1071971067906097160) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 7114244120) (lf 936842186350706730) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1035927976698888244) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185305) (lf 138002266234954) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695903) (lf 109960491499572) (lf 7969669061156398088212) (lf 1695903)) (node (lf 1466419) (lf 102265050841116) (lf 999913472794427460) (lf 1466419)) (node (lf 53332287234073) (lf 8412580088802280210486) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 1130507970409906202) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 112159514902604) (lf 7969849206241004863510) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 864791188308672552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 12483117114) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 138003608961118) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 5771690008) (lf 8781442902787499622436) (lf 2617548835)) (node (lf 47833655337027) (lf 11543150636) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906480301) (lf 1008918473831350348) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 101165404733448) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134925950981) (lf 105557411561483) (lf 6051225687487578062860) (lf 40134925950981)) (node (lf 11068532857727317475340) (lf 15301640216) (lf 999895880608284720) (lf 11068532857727317475340)) (node (lf 5436465225) (lf 918844280247222324) (lf 5436465225) (lf 5436465225)) (node (lf 893021) (lf 138003205521416) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 936830091722784788) (lf 1543675923)) (node (lf 1387172460461703188) (lf 112160655638556) (lf 130857453862982) (lf 1387172460461703188)) (node (lf 104576584825608357357961242) (lf 1026920777310191670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 1130514568150859812) (lf 3522845) (lf 3522845))) (node (node (lf 837755303000948874) (lf 1106006) (lf 1071984264730230806) (lf 837755303000948874)) (node (lf 106115691405495) (lf 918839882200645672) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808365607) (lf 12885639232) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 138004682096710) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 11543085080) (lf 7969930278730879074340) (lf 1351717)) (node (lf 48933166948361) (lf 7379562415175108132908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315529777) (lf 1035951066443415638) (lf 7315529777) (lf 7315529777)) (node (lf 3391869) (lf 999889283538255880) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 102258473893899) (lf 972874282441244680) (lf 286731)) (node (lf 56628540153895) (lf 12214255640) (lf 936849888703545382) (lf 56628540153895)) (node (lf 113813212455107) (lf 1026915279752052780) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 15435874394) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 327691) (lf 7969786150348663422988) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7379472334386467536924) (lf 15570763844) (lf 3288719403)) (node (lf 5839151171) (lf 136347495612468) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 1130494775867523092) (lf 3285391) (lf 3285391))) (node (node (lf 10182728842672787832836) (lf 102263910219834) (lf 8191093041535610290198) (lf 10182728842672787832836)) (node (lf 105015642841255) (lf 10469851164) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269275294) (lf 7379562422871689527354) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244337) (lf 1130500274902138922) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 15301640203) (lf 999900282681540634) (lf 4228112411)) (node (lf 141300197744825) (lf 123151745499176) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904835899593) (lf 1117002666804428872) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 76970377445384) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 126452897726488) (lf 118753161936904) (lf 1335435)) (node (lf 26940786647049) (lf 13422362648) (lf 127554489466918) (lf 26940786647049)) (node (lf 130306155323595) (lf 9150611975841031946284) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130791) (lf 1117018059967381604) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 1026915279751708683) (lf 7969903243938975268876) (lf 385055)) (node (lf 3288703017) (lf 7084369465202851627036) (lf 127558248497246) (lf 3288703017)) (node (lf 52232641372183) (lf 16643981364) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 137998776172566) (lf 3260685) (lf 3260685))) (node (node (lf 100065692762246) (lf 918844284475113544) (lf 792716002487304214) (lf 100065692762246)) (node (lf 34638576115755) (lf 102258474123304) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248821457) (lf 102260621885498) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 936845487771353136) (lf 3277119) (lf 3277119))) (node (node (lf 15100797085) (lf 837755296490422296) (lf 7010528450110397169700) (lf 15100797085)) (node (lf 6644359235) (lf 16643981352) (lf 6644359235) (lf 6644359235)) (node (lf 893035) (lf 112156226535500) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 747680004065902600) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 85771235835932) (lf 1071978764487606280) (lf 4630814725)) (node (lf 102266125508746) (lf 125351037190168) (lf 855785096081817648) (lf 102266125508746)) (node (lf 7449731147) (lf 102260353220660) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315186392) (lf 137998775795720) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3288473613) (lf 5771788299) (lf 6493992585651732906004) (lf 3288473613)) (node (lf 3557187603) (lf 7527172387765978988572) (lf 127558247759940) (lf 3557187603)) (node (lf 15101272265) (lf 900819986804178998) (lf 15101272265) (lf 15101272265)) (node (lf 3408153) (lf 1130517866014703642) (lf 3408153) (lf 3408153))) (node (node (lf 50031738707987) (lf 6040502279) (lf 936831191234412566) (lf 50031738707987)) (node (lf 12685107373) (lf 1008906378532012072) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426180) (lf 109964048269376) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 1130514569895690302) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 7113867288) (lf 999900283352629284) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 819749695953223724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 9150611993433217990732) (lf 7449927759) (lf 7449927759)) (node (lf 3539315) (lf 936833390257324040) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79790579942186610048679940) (lf 9060401192) (lf 7453178237092054122508) (lf 79790579942186610048679940)) (node (lf 130304007577771) (lf 868376) (lf 127555160555568) (lf 130304007577771)) (node (lf 6510223437) (lf 1026930672914726964) (lf 6510223437) (lf 6510223437)) (node (lf 2056381) (lf 1130485979237498892) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 100064886964278) (lf 7969903248337021779988) (lf 1812127763)) (node (lf 34638307680295) (lf 1116978477548617756) (lf 8781650089261079969866) (lf 34638307680295)) (node (lf 6241869901) (lf 12214517814) (lf 6241869901) (lf 6241869901)) (node (lf 3211559) (lf 127554355683364) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 125351037190155) (lf 7969732114849716273178) (lf 51129237020685)) (node (lf 105565935583414) (lf 105560230330408) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808136231) (lf 1026926275271098432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277139) (lf 1130534361910591562) (lf 3277139) (lf 3277139))) (node (node (lf 55528357437477) (lf 112155286732824) (lf 8781623046772594769956) (lf 55528357437477)) (node (lf 128107668971721) (lf 864785693569187884) (lf 128107668971721) (lf 128107668971721)) (node (lf 202317522141232) (lf 1035953265466703958) (lf 202317522141232) (lf 202317522141232)) (node (lf 3506557) (lf 101166210138120) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 109960223064088) (lf 12348604424) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1035930175722176536) (lf 1071957877524906022) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 11543429164) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 8486529217773582450784) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 819749693805658123) (lf 101164465553420) (lf 112710479093893)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 122058139484230) (lf 3154468903)) (node (lf 1728659) (lf 136347495645236) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 1130507970007253012) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 1008908580441292858) (lf 828753600967917590) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 837764092583575592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 7527172404258653405242) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 138000118366250) (lf 3473717) (lf 3473717))) (node (node (lf 6375858207) (lf 15435874315) (lf 972862187813519386) (lf 6375858207)) (node (lf 12953559225) (lf 737320) (lf 12953559225) (lf 12953559225)) (node (lf 136355080093896) (lf 13422510152) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375461) (lf 999876089398525960) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 196619) (lf 118753161953288) (lf 1597603)) (node (lf 1400875) (lf 1026932871938015256) (lf 1044949473899970598) (lf 1400875)) (node (lf 129756332400842) (lf 11543593004) (lf 129756332400842) (lf 129756332400842)) (node (lf 2039929) (lf 136354877866086) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 11543085067) (lf 1071984264059142156) (lf 1187979)) (node (lf 3288670225) (lf 8264961085922410414108) (lf 999903577189695550) (lf 3288670225)) (node (lf 1777753) (lf 837769592020877366) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 1130522263792844822) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 1008916276754251848) (lf 101165136642070) (lf 48929945346069)) (node (lf 11585104751532957909034) (lf 5771788328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181475939) (lf 12482953274) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 1130534360165761072) (lf 3440961) (lf 3440961))) (node (node (lf 15101075613) (lf 85767678558232) (lf 828759099465662500) (lf 15101075613)) (node (lf 14161633475) (lf 900814488306352172) (lf 14161633475) (lf 14161633475)) (node (lf 893029) (lf 112157300277324) (lf 893029) (lf 893029)) (node (lf 3309935) (lf 82468069883912) (lf 3309935) (lf 3309935)))) (node (node (node (lf 90169886736517) (lf 10470121500) (lf 6272568601973985820684) (lf 90169886736517)) (node (lf 26941055131685) (lf 737304) (lf 972878686393663536) (lf 26941055131685)) (node (lf 14027448523) (lf 900825483422728244) (lf 14027448523) (lf 14027448523)) (node (lf 1153058409375531192) (lf 138000118136840) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5436219409) (lf 123154362794036) (lf 828753600833699860) (lf 5436219409)) (node (lf 12550856883) (lf 8486403079600620503068) (lf 999910174259494982) (lf 12550856883)) (node (lf 136354476007624) (lf 918834385313693750) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 1130534358689366042) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 123154362794070) (lf 127553415725078) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1116992771199516712) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132901) (lf 112163071557696) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457353) (lf 1130534361105285182) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 864785690750451736) (lf 936838887815807012) (lf 11476967587)) (node (lf 44535120453701) (lf 9150404810258172526636) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958118) (lf 13691076684) (lf 1958118) (lf 1958118)) (node (lf 3424633) (lf 792723697592205320) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 123154631229480) (lf 7969732107153134878732) (lf 106507)) (node (lf 97318390243469) (lf 819740897712603164) (lf 8191327243009885143088) (lf 97318390243469)) (node (lf 123709085573325) (lf 112155958018100) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754267504828) (lf 1130496974353940492) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12013707411) (lf 1008906381418037302) (lf 6125012669280108625942) (lf 12013707411)) (node (lf 65425170161703) (lf 1035913683048022044) (lf 1044957173300052048) (lf 65425170161703)) (node (lf 6241755165) (lf 8412724203990356328502) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 1130500274633703462) (lf 3457321) (lf 3457321))) (node (node (lf 10537361557) (lf 1106010) (lf 8191102050933888303130) (lf 10537361557)) (node (lf 1581121) (lf 112155958018088) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 136352327729216) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 138004280246352) (lf 3490135) (lf 3490135))) (node (node (lf 88253503491431971867082756) (lf 125351036878872) (lf 828755801064947750) (lf 88253503491431971867082756)) (node (lf 15571026121) (lf 900814489246040108) (lf 15571026121) (lf 15571026121)) (node (lf 974899) (lf 126450951569494) (lf 974899) (lf 974899)) (node (lf 9060401163) (lf 972868784883023880) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1204357) (lf 5771558923) (lf 122058139484168) (lf 1204357)) (node (lf 100066766635142) (lf 1026926274868150296) (lf 8781505954281794551846) (lf 100066766635142)) (node (lf 44535388921869) (lf 1116987273641672748) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 1035951066711900256) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 864785690750451723) (lf 936825693676273676) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 819740897712701468) (lf 972888582535184458) (lf 7449468967)) (node (lf 14497235092) (lf 1117015860944044084) (lf 14497235092) (lf 14497235092)) (node (lf 3178761) (lf 1130534358286712852) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 12483354682) (lf 8191102048734865047574) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 94563771711528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401323098192) (lf 9150485882748046737466) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 138004279935018) (lf 3359035) (lf 3359035))) (node (node (lf 1826975) (lf 868363) (lf 6272640672762163413028) (lf 1826975)) (node (lf 17248559289) (lf 15033172008) (lf 17248559289) (lf 17248559289)) (node (lf 61030076801099) (lf 9150593976835685220424) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 792714901499052040) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 819740897712504843) (lf 127556905418760) (lf 1409359877)) (node (lf 58827831894059) (lf 6040502296) (lf 7969786166841337839658) (lf 58827831894059)) (node (lf 129756332400780) (lf 918834384642424884) (lf 129756332400780) (lf 129756332400780)) (node (lf 206716307144792) (lf 138000118751274) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302667) (lf 102263909990452) (lf 6272568606372032331796) (lf 1302667)) (node (lf 12886352044) (lf 7527109337371195686940) (lf 122052099489860) (lf 12886352044)) (node (lf 66526426882121) (lf 837769593363054646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 1130494776270176282) (lf 3326223) (lf 3326223))) (node (node (lf 10330573011789929414664) (lf 109960491778120) (lf 972878684648833046) (lf 10330573011789929414664)) (node (lf 105015911276699) (lf 126450682724392) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181459523) (lf 123157785346106) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 114361558327376) (lf 3547567) (lf 3547567))) (node (node (lf 123158188507292) (lf 94560953106456) (lf 7674638258362913259556) (lf 123158188507292)) (node (lf 55530505150531) (lf 1008900880973856812) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315693613) (lf 112157300310092) (lf 7315693613) (lf 7315693613)) (node (lf 3441009) (lf 127553415331848) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 100064618266664) (lf 7674521151578461880332) (lf 319495)) (node (lf 59926672416805) (lf 1117015860944044056) (lf 855780690921766960) (lf 59926672416805)) (node (lf 16040714443) (lf 1026926274868150324) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 16844881928) (lf 1007675) (lf 1007675))) (node (node (lf 1450129) (lf 9329000500) (lf 936849887495585812) (lf 1450129)) (node (lf 12550824083) (lf 918820091930968092) (lf 1071971067906097222) (lf 12550824083)) (node (lf 52232909905947) (lf 9150503894947532996662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 1130500274499485732) (lf 3375389) (lf 3375389))) (node (node (lf 102815008776339) (lf 126453166162006) (lf 8191291199919214952470) (lf 102815008776339)) (node (lf 96111964126363120197550110) (lf 102261695397928) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757741858980) (lf 12885606464) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260747) (lf 138004682096708) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 94564040146968) (lf 936838887815823396) (lf 15235080355)) (node (lf 44535120453641) (lf 8412553061706957799468) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 7114276950) (lf 16040902862) (lf 16040902862)) (node (lf 3539321) (lf 90164651393032) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155211) (lf 126450682626059) (lf 828753600296828940) (lf 1155211)) (node (lf 103915460010125) (lf 85767678656540) (lf 972881985465417790) (lf 103915460010125)) (node (lf 123709085556881) (lf 112157300195380) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303889002688) (lf 137998105100300) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161207443) (lf 100064887128118) (lf 7453178242589612261398) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8412724189696705167388) (lf 8781650096957661364312) (lf 11437512784544503578646)) (node (lf 53332690001999) (lf 123157516910646) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 137999849930790) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 1035951068658057312) (lf 765696603746287642) (lf 103914386186381)) (node (lf 175926223028272) (lf 112157300195368) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 8412634141893413404744) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 1130534362850115672) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 900819985864507416) (lf 792724798580326438) (lf 94569074278532)) (node (lf 50033081294923) (lf 109962706092076) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 868438) (lf 811091) (lf 811091)) (node (lf 9328459800) (lf 93463052107784) (lf 9328459800) (lf 9328459800)))))) (node (node (node (node (node (lf 548869) (lf 100064618266648) (lf 96761721257992) (lf 548869)) (node (lf 125355869642884) (lf 1026920777309929496) (lf 101166210383910) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 9150503889449974857772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 125351439925338) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 136348502523944) (lf 1044928581433901068) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 10469310492) (lf 114361557975108) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 125351037157428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227907) (lf 1130485979774369812) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 900822189384204346) (lf 6272631657866327261206) (lf 29139004465171)) (node (lf 105015777091735) (lf 9150611967044938924060) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 126456051843126) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 138004279902246) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 15033171979) (lf 101165405077530) (lf 846763051944411276)) (node (lf 12953575613) (lf 125351037157416) (lf 12953575613) (lf 12953575613)) (node (lf 136904835916005) (lf 109957203279944) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 747674506507681800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 9328869400) (lf 4698177544) (lf 1335431)) (node (lf 26940786663461) (lf 1026930672914726936) (lf 936839987327451174) (lf 26940786663461)) (node (lf 51132727140365) (lf 123156845821996) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798679) (lf 136354475212896) (lf 7986798679) (lf 7986798679))) (node (node (lf 385041) (lf 94564040146955) (lf 999876089399001100) (lf 385041)) (node (lf 3288719401) (lf 1026906483658752028) (lf 999917876880851032) (lf 3288719401)) (node (lf 48934106488855) (lf 15301640244) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 1130500273559961622) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 105562176667712) (lf 8191120063133374562326) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 1116987273641295912) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345441489) (lf 918836585679126586) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 138000521003056) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 774704900767711256) (lf 7969741127546529169444) (lf 14966579351)) (node (lf 5033730115) (lf 126450951569448) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261412394) (lf 1117002666804592712) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359083) (lf 972858889278226440) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 999917870841004040) (lf 4630618117)) (node (lf 102815948431523) (lf 136347495612440) (lf 972870983906541610) (lf 102815948431523)) (node (lf 7449747535) (lf 100062672109620) (lf 7449747535) (lf 7449747535)) (node (lf 141303956185273) (lf 138003608412254) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 927828394321723526) (lf 112159514787892) (lf 8781325800401094754324) (lf 927828394321723526)) (node (lf 3691421747) (lf 7527136358968959959068) (lf 127557308121156) (lf 3691421747)) (node (lf 66526963769369) (lf 8486367065097252634678) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 137999044608026) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 1008918476045942860) (lf 8191210135125922136086) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 900819985864507432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 136351925076026) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 138004682702958) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 6040125464) (lf 909828290805055524) (lf 2885984291)) (node (lf 56630687899719) (lf 7084369473998944649260) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307430383788) (lf 9150593979034708475980) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391859) (lf 855768595756695560) (lf 3391859) (lf 3391859)))) (node (node (node (lf 22541666230281) (lf 109960223064104) (lf 6125012663782550487052) (lf 22541666230281)) (node (lf 11068532859376786243596) (lf 126450951569432) (lf 936845484885590064) (lf 11068532859376786243596)) (node (lf 6510223439) (lf 109956934729780) (lf 6510223439) (lf 6510223439)) (node (lf 1711434936395595868) (lf 138003608223752) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 864791188308672523) (lf 936830091722801172) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 85767947468828) (lf 8191291228506517274698) (lf 11363716796102272647188)) (node (lf 104576584825608357357895706) (lf 1035927976699150390) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178789) (lf 1130517866685792292) (lf 3178789) (lf 3178789))) (node (node (lf 837756402512576650) (lf 704523) (lf 6272631660065350516762) (lf 837756402512576650)) (node (lf 106115691372703) (lf 105558888153128) (lf 106115691372703) (lf 106115691372703)) (node (lf 56631493189671) (lf 8412724209487914467392) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 1130517869235929162) (lf 3211601) (lf 3211601))) (node (node (lf 55528088969251) (lf 102258474123288) (lf 1044949473765752868) (lf 55528088969251)) (node (lf 48933703852041) (lf 7527136367765052981292) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522370640) (lf 123152416637014) (lf 202317522370640) (lf 202317522370640)) (node (lf 3416479) (lf 127554354970632) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 102263909990424) (lf 127555160375304) (lf 548875)) (node (lf 56628540137507) (lf 918836583665713176) (lf 972878685722574886) (lf 56628540137507)) (node (lf 927853687049044106) (lf 1035922479141011500) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 136347495776346) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136398098442) (lf 1138728) (lf 8191147079233580695564) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 7527046286976412385308) (lf 130854232637508) (lf 3288719399)) (node (lf 5839151123) (lf 704564) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 1130496974890811412) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 102263641817146) (lf 1044925283570057238) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 136349911810076) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966964382) (lf 7527136375461634375738) (lf 14966964382) (lf 14966964382)) (node (lf 3375413) (lf 138001058709546) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 126453166194790) (lf 8191210137324945391642) (lf 6375596059)) (node (lf 12953575601) (lf 125351037190184) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129425608) (lf 13422477384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 76970511663112) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 126453166161944) (lf 122052099473416) (lf 1597579)) (node (lf 1333091880732508196) (lf 112155958018072) (lf 8191264187117543702566) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 125355869110316) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 15301689444) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 94565113888779) (lf 8191264172823892541452) (lf 647199)) (node (lf 4362477613) (lf 7527091322972686172188) (lf 1071978769453793374) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 7084387493895012302902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 137998776188950) (lf 3293453) (lf 3293453))) (node (node (lf 100066162565254) (lf 109960223178824) (lf 7969786155846221561878) (lf 100066162565254)) (node (lf 34638576115739) (lf 105557411659816) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214564909264) (lf 1008908577555529786) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309887) (lf 1130517867491098672) (lf 3309887) (lf 3309887))) (node (node (lf 15101075615) (lf 864776894657298456) (lf 7453250307880231714852) (lf 15101075615)) (node (lf 5570650179) (lf 819749693805723692) (lf 5570650179) (lf 5570650179)) (node (lf 7315742821) (lf 1008918473160179788) (lf 7315742821) (lf 7315742821)) (node (lf 3506539) (lf 792716001010696200) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000375941) (lf 1008892087766876188) (lf 130857453862920) (lf 10000375941)) (node (lf 837764100167843978) (lf 126450683035672) (lf 101166881472560) (lf 837764100167843978)) (node (lf 6375989319) (lf 102261695397940) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315186360) (lf 137999044263944) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957261) (lf 9328836660) (lf 738671707447132180) (lf 5435957261)) (node (lf 3959873587) (lf 900805693153017884) (lf 130857453862980) (lf 3959873587)) (node (lf 16711950553) (lf 900819987072614454) (lf 16711950553) (lf 16711950553)) (node (lf 3424537) (lf 1130522264061280282) (lf 3424537) (lf 3424537))) (node (node (lf 85231410240267290920763402) (lf 9060434006) (lf 972859988790247446) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1026920777309929512) (lf 12685107357) (lf 12685107357)) (node (lf 13134604257418382426148) (lf 918839883140268096) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260743) (lf 1130517868430622782) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 136347495235608) (lf 1071957877390688292) (lf 3422904355)) (node (lf 98531217821735768226848774) (lf 8264961094718503436332) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 125358016593996) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 127553683800072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 6040125451) (lf 8191048000041778364428) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 16643981336) (lf 8191264192615101841456) (lf 95119232770189)) (node (lf 6510223433) (lf 109958276907060) (lf 6510223433) (lf 6510223433)) (node (lf 2105581) (lf 1130488178260787212) (lf 2105581) (lf 2105581))) (node (node (lf 3422773267) (lf 100061598367755) (lf 8781623037976501747732) (lf 3422773267)) (node (lf 34638307680279) (lf 10469687324) (lf 1071984268219891786) (lf 34638307680279)) (node (lf 6241869853) (lf 1008906378532306998) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 1071946879120293924) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873654468628) (lf 125353654517850) (lf 828753601236353050) (lf 1279072873654468628)) (node (lf 105565935583390) (lf 1116998268757737512) (lf 105565935583390) (lf 105565935583390)) (node (lf 13208400242012121219142) (lf 125357211287616) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 972891876573773904) (lf 3359063) (lf 3359063))) (node (node (lf 55528894308389) (lf 5771788312) (lf 1044957170347261988) (lf 55528894308389)) (node (lf 127557846040777) (lf 9150449846254446313516) (lf 127557846040777) (lf 127557846040777)) (node (lf 202317387923504) (lf 125351439925334) (lf 202317387923504) (lf 202317387923504)) (node (lf 3539325) (lf 91264028819464) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994812427) (lf 111063023042568) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 12482723864) (lf 855775193363628070) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 1008900880974168108) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1026943867457142880) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 819749699509993516) (lf 909828289194442764) (lf 112711552835717)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 15570763846) (lf 4228243499)) (node (lf 14564352149) (lf 737332) (lf 14564352149) (lf 14564352149)) (node (lf 3482023) (lf 137998641971220) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1035930177937129530) (lf 7010510428015306260502) (lf 1237015)) (node (lf 9076653869361651925142) (lf 864785690750451752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517712) (lf 900822186095870010) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 1130514568553513002) (lf 3506485) (lf 3506485))) (node (node (lf 1302683) (lf 136348770959466) (lf 8781559990880253329434) (lf 1302683)) (node (lf 12953559217) (lf 1026943867054456872) (lf 12953559217) (lf 12953559217)) (node (lf 136355080077512) (lf 8412724213885960978504) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391845) (lf 675621309442588680) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 1138712) (lf 122052099489800) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 1035940071326973976) (lf 8191327237512327004198) (lf 58827026571307)) (node (lf 114362968260748) (lf 136350985551916) (lf 114362968260748) (lf 114362968260748)) (node (lf 1693419988264583256) (lf 16643981418) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 11543863340) (lf 5682272796012252938260) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 9150404801462079504412) (lf 8191327250706466537534) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 837769592289312822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 1130525562327777302) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 1026930675263766600) (lf 101165136658454) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 6040223784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778806339) (lf 1026922976333479994) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 138001461477438) (lf 3473729) (lf 3473729))) (node (node (lf 15101075601) (lf 1035913683047514136) (lf 7010555471708161441828) (lf 15101075601)) (node (lf 15235375299) (lf 918828887084269612) (lf 15235375299) (lf 15235375299)) (node (lf 893005) (lf 13690912844) (lf 893005) (lf 893005)) (node (lf 3342703) (lf 936831191234035720) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 94567060045864) (lf 6493929530858903093260) (lf 1105927)) (node (lf 26941055131661) (lf 1026943867054456856) (lf 999900284157935664) (lf 26941055131661)) (node (lf 14966989007) (lf 918839882200645684) (lf 14966989007) (lf 14966989007)) (node (lf 2056315) (lf 138000520839176) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 123154631229492) (lf 7969759133148945661972) (lf 1187981)) (node (lf 12282388643) (lf 900805694495195164) (lf 972891874627551302) (lf 12282388643)) (node (lf 52233044189259) (lf 918834385582129206) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244315) (lf 1130494776941264932) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 125353386082390) (lf 7674755344256643710998) (lf 87421711769747)) (node (lf 1564735) (lf 12214255656) (lf 1564735) (lf 1564735)) (node (lf 129757943210210) (lf 1008911876090413120) (lf 129757943210210) (lf 129757943210210)) (node (lf 3490121) (lf 16844898372) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 900814488306286616) (lf 972867685371641892) (lf 12013838499)) (node (lf 48933166964805) (lf 100067101294636) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 136353133035596) (lf 16040902862) (lf 16040902862)) (node (lf 3449251) (lf 101166075904008) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 125353386082344) (lf 8191093036038052151308) (lf 221195)) (node (lf 130304007577765) (lf 837755296490520604) (lf 1044953872617635888) (lf 130304007577765)) (node (lf 123709085573321) (lf 112156226453556) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 1130500272888872972) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 6272586621870053474326) (lf 14161191059)) (node (lf 65425170161687) (lf 85769021243420) (lf 8781650092559614853200) (lf 65425170161687)) (node (lf 1826911) (lf 8486511180285328752694) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 138001058676774) (lf 3522857) (lf 3522857))) (node (node (lf 10537361549) (lf 737291) (lf 1044926383350136858) (lf 10537361549)) (node (lf 175926223028272) (lf 112156226453544) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 918844280918343752) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342681) (lf 1130534362313244752) (lf 3342681) (lf 3342681))) (node (node (lf 88255274378863047984037892) (lf 7113965592) (lf 1044928583178731558) (lf 88255274378863047984037892)) (node (lf 127557846040777) (lf 900814489514475564) (lf 127557846040777) (lf 127557846040777)) (node (lf 1007715) (lf 1117019159478976598) (lf 1007715) (lf 1007715)) (node (lf 85770966892568) (lf 999890383049900040) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1335429) (lf 9328836632) (lf 15570763784) (lf 1335429)) (node (lf 126455045701766) (lf 12885426200) (lf 91264163282982) (lf 126455045701766)) (node (lf 51132458688581) (lf 11543461932) (lf 51132458688581) (lf 51132458688581)) (node (lf 958517) (lf 9150621011627589025888) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 900814492534374444) (lf 1071933684510654476) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 918820090991247388) (lf 127556906319946) (lf 7449600047)) (node (lf 1720468) (lf 15033172020) (lf 1720468) (lf 1720468)) (node (lf 3211529) (lf 1130488178931875862) (lf 3211529) (lf 3211529))) (node (node (lf 47832446984211) (lf 12482723851) (lf 1044926383081701398) (lf 47832446984211)) (node (lf 136902151184567) (lf 94564040146984) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025179345) (lf 109963645616186) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 1130534359763107882) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 1138794) (lf 828753601907441700) (lf 10671579287)) (node (lf 17248559281) (lf 1035953265466703912) (lf 17248559281) (lf 17248559281)) (node (lf 61030076801067) (lf 123158724870216) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 101165002031112) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 819740903416971292) (lf 972891874627551240) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 123151745466392) (lf 1044931881982099498) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 100061329932340) (lf 1695823) (lf 1695823)) (node (lf 136905775456473) (lf 138000521404464) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695883) (lf 105557411659787) (lf 6493929535256949604372) (lf 1695883)) (node (lf 11879678096) (lf 837755298369716252) (lf 15569829956) (lf 11879678096)) (node (lf 48934106505241) (lf 102266795671606) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178773) (lf 1130496975293464602) (lf 3178773) (lf 3178773))) (node (node (lf 1261056275853262856) (lf 13422878792) (lf 999900282413105174) (lf 1261056275853262856)) (node (lf 105015911211163) (lf 136347495333928) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 125356808634426) (lf 15504023779) (lf 15504023779)) (node (lf 3359043) (lf 138002669437008) (lf 3359043) (lf 3359043))) (node (node (lf 123158188507280) (lf 3489988632) (lf 7969786163542802956324) (lf 123158188507280)) (node (lf 55530505183301) (lf 1026915279751774252) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315497005) (lf 13690945612) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 747682203089190920) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 102258474024971) (lf 7969669056758351577100) (lf 581639)) (node (lf 11068262641749675245580) (lf 15033171992) (lf 96761721421872) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1035933474257109044) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 16844898312) (lf 2056379) (lf 2056379))) (node (node (lf 1712273) (lf 136348770959412) (lf 972878684514615316) (lf 1712273)) (node (lf 837769598262853778) (lf 8265060165114212745244) (lf 999917870841004102) (lf 837769598262853778)) (node (lf 52232909840411) (lf 112162400469046) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 138001058660388) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 9329000534) (lf 8191327228716233981974) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 1116994970222805032) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 129757943210148) (lf 1008911876090445888) (lf 129757943210148) (lf 129757943210148)) (node (lf 3293515) (lf 138002265882694) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 1026915279751708696) (lf 972867685371658276) (lf 12013887651)) (node (lf 48933166964745) (lf 837764095804915756) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976913) (lf 136347495645270) (lf 7449976913) (lf 7449976913)) (node (lf 3187075) (lf 909817289648668680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1269899) (lf 126453166161960) (lf 8191102043237306908684) (lf 1269899)) (node (lf 130303739076749) (lf 85767947091996) (lf 999903583229689918) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1117004865827602484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 1130514566540247052) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 7969687076654419230742) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 8486511165991677591580) (lf 1071984269159415896) (lf 11437512780695877238806)) (node (lf 53332690001951) (lf 1026920777712959542) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375405) (lf 1130514568285077542) (lf 3375405) (lf 3375405))) (node (node (lf 10537312397) (lf 123152416636939) (lf 7453250302382673575962) (lf 10537312397)) (node (lf 175926223028272) (lf 1117004865827602472) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071984270166999206) (lf 8486421118188385828936) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473755) (lf 1130534363252768862) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642914) (lf 918834384642424856) (lf 7674638259462424887334) (lf 125355869642914)) (node (lf 50032947060803) (lf 918828888023990316) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 16643981398) (lf 811059) (lf 811059)) (node (lf 94567060045848) (lf 93463186325512) (lf 94567060045848) (lf 94567060045848)))))) (node (node (node (node (node (lf 548871) (lf 100064886702104) (lf 909823886718533640) (lf 548871)) (node (lf 1368103) (lf 1035927976698888216) (lf 101166210400294) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 112161729380396) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 15301640282) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 7453277316283856453644) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 774704901304713244) (lf 118759604551748) (lf 8707709974640019669132)) (node (lf 1728595) (lf 126450683002932) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 1130488178797658132) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 918836587893719098) (lf 6493992586751244533782) (lf 29139004497941)) (node (lf 101717107859607) (lf 125354795368476) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212510) (lf 12214681654) (lf 15034212510) (lf 15034212510)) (node (lf 3178801) (lf 1071947978631921702) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 15033524320) (lf 936849887898239002) (lf 1302559)) (node (lf 106115691389105) (lf 136347495612456) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608659657) (lf 1008916274136924232) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375457) (lf 765688905285599240) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 111055641018376) (lf 1597575)) (node (lf 22542605918217) (lf 109958276907032) (lf 972868784883286054) (lf 22542605918217)) (node (lf 51132458639373) (lf 8486529189186280128556) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798647) (lf 1035953265735155812) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 94567328858156) (lf 1071933684510670860) (lf 385035)) (node (lf 4362477615) (lf 1116978477548339228) (lf 127557845844056) (lf 4362477615)) (node (lf 52232641470535) (lf 15435874356) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 138001058545686) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 8781415873493153955862) (lf 819742003734659206)) (node (lf 16644571321) (lf 11543085096) (lf 16644571321) (lf 16644571321)) (node (lf 15101272273) (lf 9150503897146556252218) (lf 15101272273) (lf 15101272273)) (node (lf 3211583) (lf 138000521019440) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 85765396856856) (lf 1044926384021225508) (lf 14966841503)) (node (lf 5570601027) (lf 15435874344) (lf 5570601027) (lf 5570601027)) (node (lf 109412288167125515646877738) (lf 13422641224) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 693636807732150280) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 85771235803164) (lf 127557845057544) (lf 2483200005)) (node (lf 837764100167843978) (lf 704536) (lf 127554757902378) (lf 837764100167843978)) (node (lf 5302214727) (lf 1116992771199516724) (lf 5302214727) (lf 5302214727)) (node (lf 141303956054201) (lf 137998104625160) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 5771788295) (lf 6125012668180596998164) (lf 1187857)) (node (lf 3959857203) (lf 864776896133988380) (lf 999917870841004100) (lf 3959857203)) (node (lf 66526426767385) (lf 105565330604086) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 137999044624410) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 112157300195339) (lf 82468070260758) (lf 50029859659795)) (node (lf 9224227823600260169882) (lf 918834384642424872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 900825484362317888) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 138001460527166) (lf 3162439) (lf 3162439))) (node (node (lf 3422855203) (lf 123151745089560) (lf 936849888569327652) (lf 3422855203)) (node (lf 56630687883331) (lf 7379517379178834346028) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 123158993305676) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 84666958954504) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40134926016521) (lf 112159246352424) (lf 6272586616372495335436) (lf 40134926016521)) (node (lf 97318390292645) (lf 15435874328) (lf 972874282441424944) (lf 97318390292645)) (node (lf 53331750395977) (lf 109957203165236) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105595) (lf 16846225416) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 900819990092513334) (lf 972858889278636052) (lf 3422724115)) (node (lf 1387172460461588500) (lf 1008892084881113116) (lf 1044949476315889738) (lf 1387172460461588500)) (node (lf 104576584816600607743361050) (lf 100062672371766) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227941) (lf 972867687720615972) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 1138774) (lf 6493992588950267789338) (lf 1286173)) (node (lf 105015911309471) (lf 1008911876090232872) (lf 105015911309471) (lf 105015911309471)) (node (lf 65428391780423) (lf 1008911876761583680) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244369) (lf 1130522267282505802) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275619) (lf 105557411659800) (lf 8781587017975575740452) (lf 55528894275619)) (node (lf 12101460473106039095364) (lf 864785692227010604) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317522370608) (lf 1117015860944044118) (lf 202317522370608) (lf 202317522370608)) (node (lf 3441021) (lf 1071946878649925640) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 105562176487448) (lf 104465953177608) (lf 286739)) (node (lf 56628540203047) (lf 102260621656088) (lf 999900283486847014) (lf 56628540203047)) (node (lf 113263389532298) (lf 94565114232876) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056371) (lf 868442) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 94561490010123) (lf 1044931879968833548) (lf 112710479126669)) (node (lf 4228259887) (lf 774704903586414620) (lf 114361557975110) (lf 4228259887)) (node (lf 12470404365078690807826) (lf 123151745499188) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3318163) (lf 1130500273425743892) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 102260621656075) (lf 8781388851895389683734) (lf 10537312403)) (node (lf 135802505322663) (lf 94561490010152) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 864793389076840506) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1130507971483648042) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 127553684144154) (lf 4228112407)) (node (lf 17248559295) (lf 126450683035688) (lf 17248559295) (lf 17248559295)) (node (lf 136355080093924) (lf 1035937872303833160) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 909804095508938760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 136348502523928) (lf 15569813512) (lf 1335443)) (node (lf 1333088032240467976) (lf 112156226453528) (lf 7969930279830390702118) (lf 1333088032240467976)) (node (lf 130305886871693) (lf 126455380754476) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 136354743648356) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 94567328989228) (lf 8781559983183671934988) (lf 647215)) (node (lf 35737416572945) (lf 819740899860201500) (lf 130857454469230) (lf 35737416572945)) (node (lf 103367511432038939215151126) (lf 7379535399074901999670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 1130514567211335702) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 109957203165195) (lf 8191147084731138834454) (lf 819742003734659206)) (node (lf 34638576050203) (lf 109955995041832) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1026922976333447226) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 1130525564072607792) (lf 3350935) (lf 3350935))) (node (node (lf 12953297041) (lf 900805692213133336) (lf 7969759141945038684196) (lf 12953297041)) (node (lf 6644392003) (lf 837764092583641132) (lf 6644392003) (lf 6644392003)) (node (lf 7315742797) (lf 1026932871938097228) (lf 7315742797) (lf 7315742797)) (node (lf 3539307) (lf 101165136265224) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 5682272791614206427148) (lf 11074117765)) (node (lf 102266058326154) (lf 7114276888) (lf 101166881488944) (lf 102266058326154)) (node (lf 7449731143) (lf 1116994970222805044) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315055288) (lf 137999715434504) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288473609) (lf 6040223755) (lf 7969732111551181389844) (lf 3288473609)) (node (lf 3691405347) (lf 900805693421453340) (lf 936859778536783942) (lf 3691405347)) (node (lf 16711885001) (lf 8265042165009354391606) (lf 16711885001) (lf 16711885001)) (node (lf 3490073) (lf 1130525562596212762) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 6040502283) (lf 936831191234428950) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 1035927976698888232) (lf 12953559213) (lf 12953559213)) (node (lf 13134604257418382180388) (lf 8265060184905422045248) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293511) (lf 1130525565012131902) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 327704) (lf 7969849213937586257956) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 8412535047308448284716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 126457528238156) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 747687700647411720) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605864921497911300) (lf 9328869416) (lf 8781343810401557757964) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 774704900767809564) (lf 7969930285327948841008) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 1117002666804314164) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 1130493675819008012) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 100064886997046) (lf 8781650059574266019860) (lf 10134659219)) (node (lf 30239992635415) (lf 1008892084881145884) (lf 8191327260602071187536) (lf 30239992635415)) (node (lf 6510321741) (lf 100062672404534) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 1130534359360454692) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873654468620) (lf 7114276875) (lf 747682205236772890) (lf 1279072873654468620)) (node (lf 105565935550622) (lf 12885426216) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400242012121219110) (lf 126456722931776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408215) (lf 972891876976427088) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 6040223768) (lf 8781650068370359042084) (lf 55528894341157)) (node (lf 14497218761) (lf 105564659515436) (lf 14497218761) (lf 14497218761)) (node (lf 1007735) (lf 1117018059967332438) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 91264163037192) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 112159246352408) (lf 114361557975048) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 918839882200645656) (lf 7969849215037097885734) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1035922479141044268) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126035161941164210) (lf 9150612004428334268512) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 936849886958714892) (lf 112711552966797)) (node (lf 7449468971) (lf 774704904928591900) (lf 130854232637510) (lf 7449468971)) (node (lf 1769682) (lf 1026943867054456884) (lf 1769682) (lf 1769682)) (node (lf 3514795) (lf 1130514567077117972) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 102263910383674) (lf 747680006213517334) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 900814488306286632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 8265042167208377647162) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522869) (lf 1130517867088445482) (lf 3522869) (lf 3522869))) (node (node (lf 1302679) (lf 868359) (lf 1044949473094664218) (lf 1302679)) (node (lf 12953526449) (lf 123152416636968) (lf 12953526449) (lf 12953526449)) (node (lf 61030211084363) (lf 8486511190180933402696) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424613) (lf 738671705165299720) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 85771235426332) (lf 15569829896) (lf 1089541)) (node (lf 58826892337187) (lf 112157300195352) (lf 1044953871946547238) (lf 58826892337187)) (node (lf 1062963875027697804) (lf 864791188308672564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161204) (lf 137999045009434) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 100064886702132) (lf 6051207677487115059220) (lf 1302673)) (node (lf 106114751766673) (lf 100066027552796) (lf 114354578571332) (lf 106114751766673)) (node (lf 66526963769431) (lf 8412553067204515938358) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 1130534358420930582) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 1035937874518523976) (lf 909828289865531414) (lf 48929945329673)) (node (lf 11585104749883086422042) (lf 123151745187880) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806307) (lf 1035930175722438714) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 16845832262) (lf 3506497) (lf 3506497))) (node (node (lf 105563720745104) (lf 85769020735512) (lf 792723699068698660) (lf 105563720745104)) (node (lf 124258908455107) (lf 94563771777068) (lf 124258908455107) (lf 124258908455107)) (node (lf 892973) (lf 1008918473160212556) (lf 892973) (lf 892973)) (node (lf 3375473) (lf 972859988789870600) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 94560953106443) (lf 675616914483101708) (lf 73735)) (node (lf 24741897609229) (lf 1035951066443415576) (lf 127555698294832) (lf 24741897609229)) (node (lf 16040730831) (lf 105558888153140) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 16845832200) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 125353654517812) (lf 828759098391920660) (lf 11879456909)) (node (lf 12282388627) (lf 109961632350236) (lf 999913472794427462) (lf 12282388627)) (node (lf 52233044189211) (lf 8265060179407863906358) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 1130496975964553252) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 126452897726550) (lf 7969903249436533407766) (lf 102815008792731)) (node (lf 35738356244535) (lf 102260353220648) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062977070778040484) (lf 1026926274868330560) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162443) (lf 138003205521476) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 918828887084204056) (lf 999889283538518052) (lf 11476983971)) (node (lf 40136939708425) (lf 7527109346167288709164) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958094) (lf 123151745499222) (lf 1958094) (lf 1958094)) (node (lf 3473785) (lf 855774093314916360) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 125351036780555) (lf 1044925282898968588) (lf 352267)) (node (lf 103915728511117) (lf 864776894657396764) (lf 1071984266475061296) (lf 103915728511117)) (node (lf 123709085556937) (lf 1008918473160097844) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 138001058463756) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 1035927979182309430) (lf 828747003898052630) (lf 10403111059)) (node (lf 65424633159703) (lf 1116978477548650524) (lf 1071984268622544976) (lf 65424633159703)) (node (lf 53332690034775) (lf 1008906379203444790) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 1130507971215212582) (lf 3195179) (lf 3195179))) (node (node (lf 12684861595) (lf 1138778) (lf 828755800259641370) (lf 12684861595)) (node (lf 175926223028272) (lf 1008918473160097832) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 918844281186779208) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 999917872384557144) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 136347495333912) (lf 8781415882289246978086) (lf 125905692565667)) (node (lf 127557846040777) (lf 8265042159511796252716) (lf 127557846040777) (lf 127557846040777)) (node (lf 1007699) (lf 15435874390) (lf 1007699) (lf 1007699)) (node (lf 85771235328024) (lf 127554489204744) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1597573) (lf 6039994375) (lf 130854232637448) (lf 1597573)) (node (lf 1035927981061849222) (lf 918844280247222296) (lf 936839987327434790) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8412724198492798189612) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 126458870415456) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 900814492802809900) (lf 909804095509413900) (lf 7527046286980976582794)) (node (lf 1450033) (lf 85767678754844) (lf 972891881070067792) (lf 1450033)) (node (lf 1769620) (lf 1035953265466703924) (lf 1769620) (lf 1769620)) (node (lf 3227913) (lf 1130493676490096662) (lf 3227913) (lf 3227913))) (node (node (lf 47832447049751) (lf 12483387450) (lf 6494019608349008805910) (lf 47832447049751)) (node (lf 12886417590) (lf 1008900880973791272) (lf 12886417590) (lf 12886417590)) (node (lf 15101321433) (lf 918836584605384762) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 101166881923120) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 16644104312) (lf 7010510435711887654948) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 125351439925288) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 125357748158536) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 81368424022024) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 837755296490422283) (lf 999913472794427400) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 125351037157400) (lf 127555698245674) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1008906378532012084) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 138001460928574) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302663) (lf 109960223064116) (lf 828744804740546580) (lf 1302663)) (node (lf 105564995944592) (lf 837755298638151708) (lf 127556905418820) (lf 105564995944592)) (node (lf 66526426882073) (lf 7379562420672666271798) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277077) (lf 1130500273828397082) (lf 3277077) (lf 3277077))) (node (node (lf 1261056275853246472) (lf 112159246434380) (lf 127555698081814) (lf 1261056275853246472)) (node (lf 9224227824150620029098) (lf 426024) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 1035930175990972474) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 118759604838488) (lf 3178821) (lf 3178821))) (node (node (lf 123158188490896) (lf 102258474024984) (lf 8191147092427720228900) (lf 123158188490896)) (node (lf 11953832472922519257092) (lf 94565113954348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 8412724216084984234060) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 765696601867108360) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 102263909990440) (lf 8191029985643268849676) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1035953265466703896) (lf 936845484885573680) (lf 11068532859376786292772)) (node (lf 1071978771065200842) (lf 105560230330420) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1007725) (lf 138002265882632) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 425995) (lf 999900282278887444) (lf 14027202705)) (node (lf 29140480991253) (lf 8486421093999130017820) (lf 127557845057606) (lf 29140480991253)) (node (lf 50033349713947) (lf 100061598629942) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 1130507971080994852) (lf 3440925) (lf 3440925))) (node (node (lf 711654513434574986) (lf 136348502523990) (lf 8781623039076013375510) (lf 711654513434574986)) (node (lf 11732417495893667069982) (lf 12482723880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 1026926274868363328) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 138002668585030) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 94565113888792) (lf 127554355249188) (lf 15235113123)) (node (lf 48933703852101) (lf 9150422824656682041388) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976881) (lf 737366) (lf 7449976881) (lf 7449976881)) (node (lf 3219847) (lf 936838887815544840) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1400971) (lf 9060565032) (lf 7453250294686092181516) (lf 1400971)) (node (lf 6936768500368374268044) (lf 1008892084880736284) (lf 127556101013566) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 13690830900) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3187075) (lf 1130517865075179532) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 8191048005539336503318) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1008892085552283676) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393756454942) (lf 9150611981338590085174) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 1130517866820010022) (lf 3391789) (lf 3391789))) (node (node (lf 12684861589) (lf 123154631311456) (lf 7674611231267590848538) (lf 12684861589)) (node (lf 21475369008) (lf 13690830888) (lf 21475369008) (lf 21475369008)) (node (lf 1108013067185963174) (lf 918844282260521032) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490139) (lf 130857453920366) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 100061329932312) (lf 7969786164642314584102) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 8265060173910305767468) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1026943867054456922) (lf 679987) (lf 679987)) (node (lf 94560952975371) (lf 972870983906312200) (lf 94560952975371) (lf 94560952975371)))))))
set_option maxRecDepth 524288 in
private def p37731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x364a19c04f01315016a0286eca8631ac43ee86a4a85f19746a0467f80721a3c03782130d36004c33f874707954ece22993b2a7ef112c2278f5c8d271d4405886930d751a3e37486ef0cfe1a3c34d874f27ed1a1e343942d8d6a02c2a15c0b10d621ad433f86870d361d2c9fbd3f700dd50a63e6874aa84f09b412554258dde1e143a7542380b6017477d54218522178477f8f5f2836113c377868f0e9e0f2c1d493cb1ec9507e0e0824ea83b0c147a1541b8392084a9d9c07b276550660be81b6a82f0ea425583cea82b00bc127541380b6197410893ad0382093c785540f8b3e0ea426e8408a75301f49d448af80ee095406593f4837f06fc9e993b7278222bc78654038d860482790c44508a23c5c99a8f189cef038407593bf1d7922be7908f45037e4f049e9865d03320db41b882e9061a22bc73b53e980d6000409048af9d4e095414b807700c24fa40c480eb00b2032c12a829700ee22bca0780c5087a500aa08c4ab1e6d503e06e85e11e7922be04088af0b3e3ce29f4c3731d824e2c9e2801b005e059c0fd8edd0196010c9f4940d810e0ad4353940b8fbe1c22790d3c11e414fb604093eb88a603120dfc06127d607449f68199037d4ffe9ff80b0a8131f3436154078d8650163e686b4a7ff1adc9a68120837f035403d93e500c23d1432e8371018a0ba418693d927e64ffc7608f21052210f4753805901d606fc067940381623cdc35a86870d8604942f084ab1e7a11547a141bf9cba394ca00845308aa06fc72f8e650b3e12ac6ed54018bc239829ffcea703123b029fec5e11d954fee9fc8ecf03223a729fcc189031a3ad29fbc00507954fd614893a700b2017475653f380ea01dc75e53f181a6033c73053eb80f64f940308f450cba06641b6837106e60c0c18680d5018a4f649f593f11e1a3a9c7908ec1052e062403a843d00b24e9c0678e56a7e33c849f88edca74301ec0be93a0a7e3094c78646c18fba1b029d2d3a50d354fbe2558124a7db0c0c10d46d78f621b5a9f5c65d06e20c0c76e93e99e4208ac72b53e78cba08e45af53e58cba075c12753e38abe0f3a9f0c65d070e0c0c1b553df85d20dcc9ad53dd851a016c32e80b1274e1ad41b9868706d61bb41748210a7474e8c9d38f75273e08129edc18902414f660ba93c4a6b70ad49ad8210a7af4f1c9e953d58fbe1b4a9e9c66b0cd219741428289279f01fc9e753d185124f3e0e9824ea79b10542168f631eb63dd41d183d30eb63df49e5c4590a194f263ee87468eb7110402e818d01621ac435a867f0d0e1d8c3a5846f09ee0f22345c7df0d651a0e0a786d30dae1a0c34586b30eb602c40038402a78f066432e838d06d93d169e08f44a78b19749e1c07d02c14e76307860300be018418b939ca78319740cc838906d94efe0cf938aa77b03bc09353bb824201ac9dcc6c10fba1a6a9dbc65d276b01fc12553b3885a103a9a3c081268d4ec634786ee8f4f1f943d353af8dde02c434786b8a75319749d44205a66a3df20fec1fd003a0812182c65d060a0e241b540a9815602a49d6c1c904214eae2868f7ca75303dc0b253a7856a02c438393a58fba1ac29d1c0d3056a1c1c33f86b1016211047b153a1809a02629cfc44d1ec54e7632e80bf06e14e6e9cb8eeea73301849cbc1d104354e5603081d104391ef62f386958d2a1ef29c9c01f006607ea3f0c7e10cc94e463068496a71f276425d89d4a71b1184219538b8cba4de603e81648d330cd438d86990f9e18da0edd3790e3507660ec81db0c2d4e2626793878b12192a9c2c4f10a2d4e0e30f8634a70305140b65373a6e61c6a9bdc7d10e1f1f9438745198cca14649bd87e2a6ff18b433b831d0c9d1a5e3c686970e6e0de238cc7ef0e314df627482b1265d4dee3f28788a6f31fbc386534985c61c4633293490e211f1e08d82fa8eef1f1c30046db8eee1fbc36d46cf8d2e1b3a9bbc069097a3eda9bac7ef0eed4dce3f787ce8edb1fbc3b653718cba0d041a182d904914dbe36f936d8faa1c42257c6290972046c257536b8b7e10ca9b4c4cd0cea192a9b3c6350a2a12163e987d50f1511f623e80b909094d960ea81d326b14d8e9ac936180fe074c124535f81de044a329c6750ca54d76089802f04014d6e37487dd0e0d0d1632e834b06894d6632e8344a6af02dc05c8504a6ab0d3c33953538172030c0dc535187b240da9a7c74d269b1ec4362534b8cca1e5c9a4c7d50fcd4d1e22c8412a68b11740625343833614129a0c62b0ca106fe99a9336837706fc05b81baa67f148422a8482a67b19746a1533b81b64ce61cb82c08a5714ac33953379cbe137473245078cf219ca281c5070186140a99ac19b26671484998c4550a114cbe33283770fc61f9439846398c46131431c532d8b861834995c3530ce54ca6306932786a219ca992c4eb0cb20ffc2d784e1264719943bb93218fde1f82123c1d7048d4c7e32c85af07fe169298ec6190c6e153498dc7d10f2b1f943ca53198cb213ac2de825f262f199438187bf0fd14c5630693138b8619ca988c65909d60ffc273530f8c32188425f863881fb03f40af530d8c32188c31c530b8922124c01a53098b6e0ab42f643338cb60b341ab8332a60f13a432c84f709121382982d305199613046705305896e12ec6675303855a16dc12f5301841608b231ac6190c694bfe234846d1b89) (ReplayFast.packedGroup 6 0x654a668ceaaa3333c465e8145156e06ac67d84f719d532f632e8cbca8f304540ca80c30176183c301865d1d7651040cd831b1dee3c0ca3c951709ba3bf42098efb006612ac1278ef1065e34caa8bc65d19e20d5c69c54798186545c08a94411dee183c301831b032a3aec32e94791de20cbc65e8a15023634caa3cc19b1e060454a208ef7053a51e40ca8ebb00ea061c06180bb00ae1974127824b0066074c12884131daa3bf426e8d631dea0e5c77980cf2a31549602881128e171a7c3855523807e3d1aa4bc0bb0cba07040e49496aa430d5c50a551f9e3a5374777551d852a0a2c791551b8bae3d4aa8cc22b274d545e2eb8f08a90f00e401d8e71290e3a2a9f1c29d1e393b5ea7095131dad088e06180bf01763d2c2098f4900660e8425593e3044554562558d32aa2702fc9cb539b85d202fc9cd5511818602fc05d805708263ab401983a104463aac2af950f87ae0f2aa86c55f0439542e1af93e986e60b029ddc0c30aee176a350c0570d421e143778211001e000c9dd46a180ae1a8436393e8aa1311449cf5405a80a0852a83c7b10e555416a758e6aaa07113475655019e460bc475254bb818e032473683972975523632e948c8d170054058868b0d0153fe3c286faa9fb4f1c7874edb8cba3b6c9e78f0a8e5b07241af87290e5a1f343c286ed0d72085c058855f08a217649cf54fb81621adc3d8872b06bd53e6a7c8ed2a9bb074ca6e412b80be04aaa7cc32f1e391d0e3e68742a9ef0804a7ac1d3050953ce07794eea9e30cbc1b054ef80be065c09454ed8e5e1d42a75c07b0cba09a4125535f82fa4d7aa74c72d0f0a1b62a18d4310161539e027826d03a607eaa72c6b30161538e785832f1e45538603f93e4a9bf52d41bf54dd8cba01fc133824ca9b7015c06494da9d2304c474854db810e01b4a6cc69f0d515356197823ca9a713a424484f709c5534627b8e18a96719749dfc19f06d93a2603b823c82c31a64a628161275201f4335860f0c0619a40ca93d927ae534c18a4161a98a4ea4a6893bf1d3e01f432e819502c205cca598e88a77f531434c94d503f64ea43078603005e07449df831aa9af0aa41bf54d580fa197400d819502c9534e18d93e526760a12a68d4c500fa2ea40f1819527164f6401794d1195207a461954d18cd619a432e824f050d533e140828701ae0b0238ec7e50e39532e05b82c0a98b39346fd8ba9298a3afc76093910d3208a475d83071d3a532c2818ecf299b12ac76354cb975229ac03484cb1b4d5316a61949529861a643078603298a0e5c18a54c5a9861a643078603298a53261cb8312a98f192419354c58d320c1c76054c381b60b02a60c72f0d5d52fe37d87850d5952f606b94bb84e60ae2a5cc07b01ae09cca1954b7a78e3afaa5ac7d30e6552ce0988a6aa9630f5c76254af8a1e140a766c6fb002a1e143464e878c6e344633287d10fca1f8a4ccc7130de71efc37946999a0e3b3434c89991a223a1c9d4819527163a1401782f104363a2a688c6991332524c6888ba9295e4ea40ca938b005e29aca5883971cae04c475354b1a962392c752822904363a82a58c13105e2086c72854af94d637eca57811b032e3a72a57ca6b133204b46fd811b1d3952b61ed93a581624e940364ecd8cba3b3403e80f102e6058a766d4ab1d3a29ac72681351d823b347688649064552ae02f80ef025552a62eb8eb6a94f08ac75c46998d324cf2a52c65d070e0daa34cc6991a0d528e0cc93c7277e4f64017801b27a607ea3bcc7e50ef11c6e2c285568d330b3432a871b1c6a186431186988e370b34654861d1752195432e83350e361fbc38694a31e6a523476054a38c1619a43068ca905c20b8c0f181ed020238b42ab86490931528615883768fa71f543e9549f8d7202c2a4ecec327523aa2753cea729374ea476054998c3a0b1c1715497849e3c3aa49c37329264cf2688c65d29263442a0fc05b0cba4eb4108941f1d7952561c38ec0a927341c1ab8d708ba3506c2af85d0a9230b1c170548f80fa1974125548d833e0dc2a45c19527b14ea60ce93a8a90f01f432e9486a91301f432e8039007639e4749948781e205e40b153a181aa4e82a42c4570bad5046a088b26a9073af42cf8ec8a8230a7ca0881bf2782520aa08d3c128222c9ca41cef50452395a99bd3371c99504632e819906e24f0418694811d4e3d0ca088c12a90311742eb547f88ae03129f7c28b051a3bc273bc0591e323c4c73b819127dd51f61d48014a8f751cc1b85479889a3beaa3bc22b1da951d607893bea8a71874a2954738186175aa2fc43d0bad514e1639452a88b517ca228e72a7bb07249ee93e7175151c603f865d0496093c12881c127b951be0e4856b042d51b6058946ba80a4eb2a34c7cd0dd9519e7518e8d1ca651960988120a8c7033c0658e46a8c308941148e4ea8bf096412a8ed68d3f1f3434f545d80be04b2a21c05b0452510aa2dc59f1df9516602c80b1280e0492a2bc4ab0a1a3c0aa2ac0d30161514e17081db066951463f7871aa89f037429381bca89b033c06593f12766391aa25c0c306e15126040840f1cf610b47af54478c3a0b849bd8636a88b094c7375443807601aaa20c65d0c1e180c0cc93c1062e0dc2a1fcefd0ad63d72a1ec7df0d4d50ee17493aca8733aec2b58ec6a643180433293210f8550de2e48e0ea86b)) (q (ReplayFast.packedGroup 6 0x3aac05886b70f621e0c1ba943304464f8c78a435b89524c82111d47306ea50cc0ca82ef29c24fcc9cd818700ae3aac05886b30fbe1bdc1978223047a0944a584223a8e60dd4a19832f032a0bbca7093f32736061c02b8eab01621adc3d8872b044602dc05f81c129c23aac10d82e927d20d6aa58c223295302dc15e54a784420ae4174837306b5525e00e821ca927197469c8d3309ba51e62558eaea8670bbca708195285705849fad4831da510262cf8408a7c7061c0cb819b1d463c6425584dd0a013aae14a93e286eb4e6ca39819505de53849f98187018602fc05d805707f2104c1ba8f1d1e220a749dd80b086eb00cc9cd819505de53849f98187017e015c14a80b106ea4eec762832f032e1974a8a8eaaa7771ad43e6874b074200cc02b83d72a1a0f2a1bac19505de53849f9939b030e015c14a80b10d6a1f343a580bf033654341ba539f85d2086a9cdd473089e11340cd8f7c9e63104c78a4f21833606647a74ed7a7c23d0a17ac69f0ecd088e177822305ea3c8c0df93bb1e610bd611182f51e4d1cb62cf8d42875f0a5419780110026054c200824285eb06541118ebf05de5384785832f05e90d7e019821a85eb19740cb819b1d4a545479742238186175c11142ed80ae50aa111c19505de53849f98057037e239411182ed05de53840df88e5075e0bd40ca82ef29c24fcc0df88e5030e015c05886b70f621cac0cb82ed06ba0d7c751832f1d390d7e0ca82ef29c24fcc0df88e5030e015c05886b70f621cac176835f05d20d7435887dd0e0e1a6c0cb83af0cd619a43968ed72a2600f41158281056a01aca22813127423a32396c19505de53849f98187065e058411c9513294e4fd21d7c19505de53849f9818700ae3c74a7c819b1efa4e7c05886b10d6e1f743d887070e560d6c9cd822b04a60ad2176c2ef29c206fc472819527e6061c06180bb00ae0ebc1768ed329f2065c0cd8eb71efa03ac9cf80b10d661ad43ef87cd0da61d2c0a984dd1ed6104c7b183a109560f241eb8f5a85db015c0ca82ef037e538447283af27e6061c06180bb28663c842cc859f0b3a0bd405886b50f9a1d2c17695191d92065c2098e9d1d8e0e8425594b107910dd606180bb00ae3da42098f6107420dd217ac4510e590bb6197865d1a72065417794e127e6061c02b865501621acc35a86b70fbe1f343d886d30e961cac1b082e928f2065c17a80eb029a13b417684891a650bd617795111d5d0bb617a82ed264151e630586690cba186c69e95130ab53c869f981870cba3af47908197033602c47518f190d6a03ac3e686c31e2612ac09283571a6550ce9f98187298a524c17494331e42065c0cd8ea31e3203aca2c84ab1e2550ce197933c8e5b113c0cd8f60875f53849f9822383363b0c7a98f0f1e9e065c75480eb075e061c39680b10d6a1f343a5822305d23d24a0fc4ab28b1500e3e69402a7ef0aac1568b6ea75f4fdc7b184471ed54e8e7a781a51d513b7635880b0997b4ecc7a548e5aa3a0a3c78748afa7e63af40e4868c8e5b11347a446c78d8e0a6c14e8ef68d8f3c2414c8f5286eb543c7ac42f785e60bac99042ef832e066c1778195030e02ec02b865d1d3a3a8475a807505ee540c1ba8ea3049e074c74f822728e63adc14d86c70d1a033c06495051d491b1e2b58eac8d1b4ebc109437585de030ca5482ef1d42066c75a9503032a3a741ba8eaf075f13742cf8e0e86eb030c05d8057081e104c7568415074215ac755803f07ae0f2c3a387dd0e7e0efa17bc0bb0cba07040e4824f1d450bbe3078603022a51e417782f706aa0c6c39682f1075e1b1c14c818700ae0dd40e1868d04211cb6a3c82ef05ee0bc408a860f0c060d5418d83af0d8e015c06794730e5a066c7be8075053219744578f19065e2d02457c187018602ec32e824f049600cc1288413274e112c7b4472d80ae0a6417883af019e51cc3638075032a061c05d8cbd0e5a1144a7d472d8cba4e8ca7c825104951b1e14c8195030e02eca0f868d8dda1f34394835e875f0bc414c8195030e030c02b8229044e0ebca8c8ec11d7e3ae41cb94dd297623943968ebc875f089c11482f106eb32f41978edb06ea0e5c66343759e1a537476e42f7a8f254a41ba82291e6a3c8c1cb82f686eb0654a948ec328f204540cd952705de1b1c79a8375075e51cc7a943af832a3b0c03a9497022a061c02b829b08a21a34a8083af04261bbc3c286b90e9e02c4a9180c91e9639e426e94eb1ac2167c787468d8536015c06780b10d6a1f3437682130b9235c21bac1951d8601d40c380b70176015c32e81a9072e5404067828d28e63d4c22893a704a2092c78788af04a639e4a198ede85df04540ca94cd03360bbca208ec285df53341b99479022a0bbc114944105ef02dc1608f2285df0454a66952728f2030ca94951b0d8e0bdc177949701d6015c34682130dde1e143a795231e9611241ba5523818602ec2098f49074212ac22683ce8d1b030c2af85db1ea60ebe2b58f48875b192419043759c7e01d40c380570caa1ae434680b1019e548c1ba80150e620eb41d787c58fca1f1430046c7a92e03ac0c380572a56084437787850d8e04942558f48aa57030ca8dc29b2a3554a608a9440aa4f51047a754cd86e651e408a860f0c060d54178831b299a066c5aa80b704520b04797551983363b3aa66c2f12a32) (q (ReplayFast.packedGroup 6 0x92c12782510066074c2088eef082a4f3401e808b1d05072e05886b50f9a1bb4346821503960bcc2ef932085ef54e40a384dd1ed6135c26d9509031a01d405280572a763c5414b835f12363d2ca3e80b10d661ad435b87df0f9a1ec437b86ed0e5654fc17b547d819e51f248dcf150cba0cbc48f891b2a870374062435f828e13747b5953b1e2a0a5ca84818d00ea015c05c835f0162033c79482c1072e3ce21afc14709ba3daca9d8f15052e029432e86b50f9a1bb41af8f4b06e20db417495312a7e3bf21afc6b70f621cac7ae80c11ed60a5c0c6832f06c20d7caa0c2e9025954f605c82c0aa77051c26e8f6b2a12063403a953b019e032479494eb1cf94f7611493dcaa7313747b280d1028e3dac26b84db2a12063403a80a500ae54e4a9d8f15052e02c435986b50d6e1f7c3e687b10dee1bb439582f700c254f47a5953fa78e06faa9ecf651ed61974197891f018a036c721c5e11e510bde14b80a50cba3bf417b8f4b06e20db4174953085ef3bf40e482971c86063403a8655065e08f412183610b62167417b553b80ae197403f93e5049e3bf40e081d305363b8c113943f0d1954e60a3845eaa63015c9d682291e720e1c7944147aa6652140a385d6829710fc02b83a9029551b602b814b87b60f2a0a3c14b1ed23dc405e8f6107520f6ca988f4f028e3c64a36941da83a4fe2a95d3ad299a1a3aa36c3db02963da41d4843f00ae51b4a955537870e3d0aa36cf69087e034403a80570e961f3435a80b1051654d20a3c0a50cba0dc41748f7101a201d402b93e5049e3c0c0e081d31dd2089c01e806f0d361f7433e8015028e51b2a98c14b1ec20f6c1d480bd087e034403a805703160bbc78c829501621ad43e6874b2a570f2ca66c55f0ba50bbe02b865d27ca093c78181d305320bbc7745493819e032473a5433881e104c20a83a12865088e11180b09e6308a4346414b8bae052c79884dd08b63d74a989492a8fb4f1c7944f31a90a54cc79882952a6e13740c6814b00ea015ca668f6501d6034422180b10d661ad43ef87cd0da61bdc3a5814d0bae3d9422180bd018202e47ae83db2a1a54ac11e4f3189ba063403a8f3128fa020422d8027082554dea42805f029651f414a95330bae01d426e8f6501a2063402b844301621ad43e6874b0d661f7c37b86d300be029405e80b91eba0f6ca86823d2a5605340708128aa1b015c0e0801303920f2ca868efcaa57059c33482512a5610cc04f552b8cd2197421b8e7d010a34a2a3ec4dd031a01d4798952f2a563c4a798cf6508864e8c7ae414b8292052c798947d1e9e4f047a1552d804e0312798d5331e6213747a593c11e713cc626e865d065e54b40128021004e03041278f30a8db3dc403a843f2a6e3c64149946caa6f3dc421f807528e254d69e38f2ea8fb01d432e832f1e3201fc9f2952f049e3c0c7b481c103a60a64774803d28fa52147b8547d80ae034421f80b10d661f7c340947d1ec154ce22d85d6aa633d2c1828f38aa5b1374197952d1e263d74a97c65d00fe093c019845b082554b61978149290a54ae22684dd00ea029433493a30102116c207843b2893035406253a380ae197478a8f6500fe4f9406893a2a86701d406883db0eb54e8e12783db1dfa074c14c8ee305df02c4113803d04471ad434f806e814b030c0ca8223019203440528e6d1d964ecc2eb9432814b512432e8d3903320294177832f1e910bbe17780a52745512605280c30446032406894491eba02940cd84dd1ec13c862938482814b066c0cc81970446034406482ef29c21974a3980a52a22546c790540f9efa12ac75b4f219e9e3aa47a98f4d1cf212ac9d98f211bb502960cd81970332088c06880c9019e0bbca708f47281e32f4197952b06be13740528f2eaa575454a94ce8127663dc2a8ac65d2a2952f674193b31ee90d7ea498f68814b0bbca708223019203440cd8f47033232f41978197281e03aca3980a5032a4fcc1d484dd1efa3a042cf835f1dd252e40d494bc997b3d3c7a68e7909ba32f2a07d4cd1cd64ecc7584f479e3239cc78b84dd27663c52766c4ab1a550d7e02b803d038a3b341214223832a088c7638223032a0bbca7093f3030e015c1af81970332066ca078f4701621acc3ef86d31d5a3c4c7a480eb065e054aa93d3e11e19548e32e951b865e34e235dc6bb01610d7e111819505de53849f98187018602fc05d80570332066c7a4940f1e8e02c435b87b10e560d7aa8cc32f2a27197439654cd9d6a1374757435fa9c23c4c1978f6109ba3d741b0841305d20d7aa07d3a3052a3d229d1d4e11e254e6e755940e9e8f030c2eb95091ec1088e0ca82ef29c24fcc0c3805728e64e6c1118ed31d7a533414b80b09e43167c7a54223a746088ca3982ef29c206647908f0f1ea63d1c75484ab1e96167c26e8ddaa81f3c3c14b8f52a747088c9cd9473032a0bbca7093f3030e015c08a81a327463c3c7a9829701621acc3ef87591e8e503c7a54f47832a0bbca7093f32736061c02b822328e63d4c78782970162030c05f80bb08264eec7a355119d463c64a87c4ab1bbd541632e8d39065e3a8c78c84ab0a01540e1748360a9f74cec18a54cda73651cc1778195018602fc05d943308264eec76254bb882a103aa58c3db026201b29f1c41508dd0dd609881228447065417794e127e64e6c0c3805728e6) (ReplayFast.packedGroup 6 0xbce1d5807503160cbc17943ab81920344a9442f39efa0a5c7b0844f0102015c05886b10fba1a941798f2f0bc23dc49d984530bba3a02179cf7d1ec2113c14b805701621ad43e6874b0dda0bcc03086b70f621cac05295491ee20eaca36855f2a0608821d5c0810742104c05c93e885e73df414b8f61014a015c30586030cba3c0c2c181c90ad6085c48a82e905e204b475a42eb828e0bdc7be81cb1ec2113c04080751e324f94781829b0ad60eac1798f4f03160baa1d5c3ab03950bae04093e51e06158c7b082eb05da15a61148f2e8ac73d841eb8f5885d73d8404080a505de55241ed8f708397051c17b8f7d1ed2072c06780c91e5e3a049e38f4f29d60baa1afc5830ad634fa0e5c14705ee3df47b481cb1e9e0bcc78c859f06be0ff67818ed7037d0d7e17b835b1e5e08a45d4435b814a1974a9b836c85e7029402b865d00fe4f949db8f03049e0dc41b68251053607040e982e906e63ba411382110dd21f7438382b52a69072e0a382f71efa072ca7082ebaa323c620e5c14705ee3df422580750316015c14e80b10d661f7c37b8f0303963c642cf832f0392090a0e5c2f71e06051c7be844b00ea062c02b829d01621adc3d8872b09b2137c722865506b63cbc11485df03960d8499e82f305d6166c99041cb8bbe01d40c5829d065a072c1aec5690ac64c821adc07f0d661f7c34086b10fba1a9417b807500ae1974a75824b049e3a0412881c100720c16a3e808707fa050e0a1801485ef051c17b830506b60d741af80c901a254fc65e435f860a051c17b835b06ba1a1c14b80812a12063403a805701621ac43ee86a506be06fc79185e11e9a4e5c65e45dd84aa38f21afc1472a1201d40c6830505ee0d6c1ae8687052e015c05886b50f9a1d2c35887dd0ec60294aa4835f0bba19746a1953b0f67172426dc3db0102015ca5d435f814a552403a818d052e135c26d833106be17767a693e11e790d7ea9d83db06be15862b385610c06195433385c90bba369c99086191c7e38d49f084cf0c9d0d7e02b80b10d6a1f343a586b90f0a1ecc32a891b278e38fa1aec18d00ea0cbc1ae865d16be019450a435d852a018411980812a12029402b866b0cd2197405886b10d6a1adc3ee87cd0f621d8c3a5872b06be4f741ae9539279a4ecc2298285081e03145f08479055a3c9468e83d71e4d4f3632e93cd1e5954e632e8d430102542402b85c90bc23c9c1ed94bba8da0f341d084f727c74f8c20853ddaa120a5402b80b10d6e1ec4395865d1e660d749e6c2b116bd4e5e12a84531c7b52eca3e435faa12015c05886b70f621cac1b0835d05d20dcc030866b0cd20b0406b9397050e0aea1adc2f706be0d6c06780c901a232f49e393cc86b70c140a3835f0d0e0a5c30182f70c16160c0409509031a01d4052805701621ad43e686ed2a724f741ad954708a6104c013954286b7542403a818d0d0e0a5c02b80b10d721e143d986b50f9a1bb43a584d709b6195432e95510ad6506c6a085cf045216ac1988e3d06b5554677b954da7823bd29eecf491df64f747935539828e542403a818d060a0d7c343829700ae02c435a87cd0dda180c17b860b0b06029432e95492aa254e403a818d052e015c05884d709b60cc4aa6954eaaa73d241b683871e6d5546aa38f5eaa9b5534a9d554f814a19749ddcef727760db2aa6c6b90f0a1ecc35a87cd0dda1d2c14b80a500ae195432e81c90ad6246c10b8e3f2a970ba41b85549810250caaa3c297014a015c32e8eff1e9a07242b5837105d2085aa9dd3c71e910d7e0a3860305ee182c2c18305031a01d432e832f2a720d7aa96c0d708750d7e1af80c901a252f21afcf09052a180c30585832a12015c05886b70f621cac1af543388a6037c7a9d52d08250d7e32e8d4106c2082c5af4305828e0d7c18294e12a7e3c3a182c305028e0d7c3438f5305ed4eee1c38ef49ea7020432e824f0066104420984530496180c305858327751a1e7a28f52860b0d7c17b81472a12063403a80571e3a3bc4787829b07561a1c36180a50cba0dc41748e771d460c1478653cda9264ecc79653bb8cd2197421d80972a764f32788c0571e123d8c7998f5b045200fc1eb806e86bf0bdc04081472a12063403a805707560d7c03094e11e263aac058943308a63c449dd8412a8675384755808109ae136c78b950b017250caa85d4e11e2e542403a818d00ae3aac05886b70f621cac78e950b2a8a4fa6a708eab27d20d72a85d4e11e2e542403a818d00ae3aac05886b90f0a1ecc35b87b10e561ad43e6874b1e3a38ec32a832d1236157ca8595458bc23c2aa85c0611e8f0884174950a9237173c2d5835a87570204052865d018e033c06480d11e8e093c01280c508a63cb4a758e7e86bf051c1aa86c70c060bdc3058583010254240c6807500ae197405886b10fba1a941af83ab0496093c01981d308261044229891b2a770514a9ccd430b923502a3ec0390115246e20a825100ae02c435887dd0d4a180c3058583011a246c04b93cd96161724584491b9cfe39c473d8e6f07b615ac11382ec8757051ca848075031a0d54363805701621ad43e6874b0d621f74352860305ee182c2c1808109ae136c32a865d1e2638ec778856b1c6235040a2832d0b560d6c78b8f4708a600e4a5d808886b7015c1ed946d079a0eac1ad435f810201d4052865d1e3a)))) (q (q (ReplayFast.packedGroup 6 0x1d2c0a394cd28d9051e0c5814300ea00441d48153065e0eaa0a1c147039a050c06780d11a7e4f1c7404ed78bae1a1a721c0b1280e048a0a1c147014a050c2864d3fa66a3d32372c30d06e1158699a93c71e99137e040841285234e740624143839a051c22e868702861cb414883318bc23c9a148c0a50cba0734aa98143839a051c22e868708aa182c30181431e9a0a4479681bf1dfe160c2b5829b84522e9a148c0a50cba07340a3845502863d341b683871e79050e0e6814708ba1a1c1488143037e05262f08f228287051c22e8455052207343438143052e0f6c22c843d00ea015c32e83050b3e0a6c05881491a850c1605280571e523bf4a1f822928410a6e35a87cd0e960a6c0a54291839a051c22c8291060a3d2c9f08f38860b0c140e6814708ba1a1ca898142860b051c22c81cd060a4f1c7a54305887a01d40e6814708ba1a1c0a1829700ae052405886b50f9a1d2c198829107b6137c26c856102950a460e6814702861164052865d05220c147a5836d070e3ce2182c14708ba180c3058583039a1a1c052865d0b3e34fc2b593ba852307340a3845d0d0e050c14b8459087a01d405280570cba052405886b50f9a1d2c376954f039215ac0a582172a963d2a0a1c14708ba07340a1829129c206fc7874291828e117422a8143039a1a1c22c843d0c16180c2c186e505220524a17829b8ad617847794291839e0c1472141cf85220a6c7794143839a050ca7095271e1d050e0e6814708ba1a1c22c84550c16180c2c18143039e3b5c77794eb29f93bbe0e693c71cf13b5e3348083083610dc32e8d28828707340a3843d00ea029432e8149028a3b5c1af814329d63c3c1b683871e19050e0e6814708ba1a1c22c843d1ce6050c7384ed7839a051c22e868708b210f478a8efd02870a6c0a1435f8072106c04486a70fbe1d941fe41cd828e0734068835f1cdf4cd47af4e4185e2167c65d472d88aa3d7a1afc147039a03240688ed700f6033c7408e6f065e031c052860b0c06197439685091dd2175c1af94bd0b064ecc77f851f0ad639041f78d189dd30184062472d828e11643964ed7a66a39fa1afc5d7266a3d947ba859f06bd3a0699a8f2c9cdf4cd4722ce7f29d63c5a396c1cd01a2032406781470cba11545f08f651e5a39fca758f17065e1cb21afc60b0c0619741af8efe9c830f741eb8f56839b051c05293cb039938e61f0846e83e702042098027081e19a4aa4952d018907360a380a5039a10f428641cd83e6073471c95191eb938e60e681470acf029428e850c85d7062c03a82ea8a3b11747b141cd828e02940e6850c84870f741ed8f670a3a3d920e6c1f3052a01d40c5805701621acc3ef86f71c8254640e680610d6a1f343a5832f028e11547b283db2a1a08f41288e43048302e415e41cd9c82171c0f9829500ea062c02b80b10d661f7c3ac86f70da60cbc30586030b0607340e7d43f285d07362e386030c16160c1978295031601d432a865d09be13641d7859f080a090c69f82410b7a07240e781cd0ace38e49904e41828e3914737806103e60a5403a818b00ae02c435a87cd0e961acc3ef86f70d621f743b1832f028e029432e8e4102960ff42af841507fe106ca4b89170482143412880b908ba02747414e45828e3914737d4811ed539160f9829500ea062c02b80b10d661f7c37b86b10fba1d8c19781471c8202941fe83ff048614340e4845d1e113906052850d17c3115422e8f7487fb0f6ca57846e83e7051c0f980a5279507ce0a383fd275e2f8414e818b028e01d402b80b10d6a1adc3e687b10e961cac0f994e11e2a3c4c1aed4e10ac611541ae86e5aa8a3c5a2b1c0a50a190d76a708061053a02e422a8f170296157c7a341f397c20a740c58147197a050c2b18f5d031601d477d84df09b20a7402b80b100fe1974125824f04a207040e986b50f9a1bb435887dd0dca0a7402b86551c823c9c7708229007a07d40f98213042216cc162835c8ac701fc14e80750316015c05886b50f9a1bb432e83051dfa50fc2b18f28860b01d402b80b1060a3bcc71ec07f0d621f7434d80570cba093c0e98ed5007a08ac03783d71df10c1603f805701621ad43e6874b014a19742b5814b0a1a11541278f2d03823cc20a1c07f00ea015c058865d29ba53ac125824f04a207040a18f5d0d661f7c34086b10fba1a9403a80571dc239ec01e8304828701d402b80b10d661f7c34086b10fba1a9471e803d1c7e3bf473883a9028538fe02b856b044e1a3271ec6b30fbe1a0435887dd0d4a01d402b8ee31cde0ea401c81438286021a65ec29d00ea062c02b80b10d6a1f343a58f151de23c4c052856b02964ccc78b4be1828e0ff49d78f1d00fe4f9478483550d8e062c03a805701621ac43ee869b024e3ccc1148f63014a2f841ee83db1ef63dd422a851d0a112f8603f80570cba01bc01c803d1d06509c77741278d6a1f343768f1d00fe4f9478483550d8e029402b865d2a3e089c0e1824f0422009401782e905e2049c75b491b85e21a8248ac9151eba10fca428f5e922b111c22094851ec9177e14782991de515a602b865d1df63c4c793807f0ac7093c11481c104250ff605282f6875752149d142f788ba1432175c0eb03970bc4a2c4147828e0bdc0e58f6105d60eac1798f4f283a0d6e7be83fd052e113c03a805703920d6c2b585690d19) (q (ReplayFast.packedGroup 6 0x2c22cbc127000a029432e8371061a0ff4a70814300ea015c7588ea32a920a5c7578407816210241e3c3c70d650d7603a84571dc23c5c7588cbd01d612ac6ed823b28b1049e1fe800529c2050c03a80a500ae0d742eb939b01621acc3ef87591dde101c03a8057000a53841ae85d72736049a1aec3fd000a538403a80570b2e3b849cd80b106ba3d3422a8f4e86bb1acc3ef875907fa3b8400294e1028601d41ae82f308aa11645f084091ec93b8622e84571ee1165e1fe800529c2050c03a80a500ae3b849cd80b10d661f7c3ac85971ddf3c3c7a686872a9210247a5459780ea015c093c0b102861974a8d86b70f621e0c35987df0eb20ff400294e1028601d405286550cba049c78b8e3b0a02552469c8e0f09fe12a42538f15065a166c2cb83a908063b8e27793209dc3197422b8f4d2a363c5a754c50d0e59101e35987df0eb20014a7080a50a1a0bce0a180751efa3c6417984091ed10ff61fe800500c2101a1fed3c707f910261d484089d030f2400883a9024a3aba1adc35b1e3132f632e8d3887fb0ff47a4800529c20ff40a1865d19790ff600280a507fa062c0c48e811d510ff600294e107fa4e6c0a1807500ae02c477086b30fbe1d647718f4f0d0e11647a583a91e713b8e00294e107fa4e6c03a805701621adc3d8872b0d6a1f343a586b30fbe1bdc3698ee1017201840a1835d065e054c008800f28da08f42af8251294d0d76a708f1908b21adc3d8872b0d6a1f343a594e1024e0d7478a4ee187fa00140a180a51dc23b8c740ce811e693b8ea878ea89dc301d402b80b10172050c32e951b0d6e1ec43c18461000a050c28084ff094e1444a854e8180c20c1c10d802f025d0ff600294e10286197422e872d07fa39ee7a48cbdaa363c4a396c18b031a3d3a1fec07500ae1cb405883fd197a0a5479a4cbd800a53841fe8f0c8e5b116c0a343fd81724ce20a3d4cd0d6a1f343a586b30fbe1b4c0a5946d028e3d2a002d3c700090736a0280b0800b07340a180050bae3d243438ef70c16180c7404005800a07347a68ef70286182c30184571dde3d220e6c143014a073421e850d28be54247be844f1e8d07360e680050ac6050c305860308aa11745f0872d1d023bfa0e6c005028602940e683fd1dfe037c4b9897701890ff60c5807500ae07342eb86c707fa02c2203c143014a3d521fec1430c16180c2c18f470ea20ff20e6c005039a1b1c770818b00ea015c05886b70f621e0c0a1860b0c06160c2038f031dfe140470584a1078a3c046c983eb1e09101e0a18751031601d402b80b107fb050c32e951b024d0736060818b000a01d405280570c1e180c22d84571eca3dc477f8f5f053202c435a87cd0e965334a0b8eb126760c4c0964005839a001421e8562800b001477b81cd014a14340a1807508ba11647a486871e9615ac1d4814b1e721d241e3c7df0eb10016002843d088211142eb8f62800b073405280050a190ebe03f80c485df020420742ed80ae0f6c1774005831607340a1807500ae117422c86c701621ac435987dd0fbe1d8c3ac80051df63bf478483a91e4a0ff2002c0750316015c05886b30fbe1d6435887dd0d4a116405e81430cba0bb41ed851d1eba0f1c20384030b3e001473d42ed80ea062c02b80b10d661f7c3ac86f70da61ac43ee869b0c061174305858308b203040a182ed1eba0f1c1d7840285db01d40c5805701621acc3ef86d30286029432e82ed065e054c69b80e101d615ac0948eb685db01d40c5805701621ad43e6874b024e32f42b594dd05da052c1138ee29eaf110c7b04f5592ee3d4e06d80c49e8f182c3018f630b0650dc7054f3d80ae02c435887dd0d3601bc001868c9df3036c0dc41cd839a3be47a44f398812100c787841b29d639e277cc1cd1dc3050c32e8efb1a720cbc78994dd1dc2089c5c94e7b9e2653ac1258e7b04a2022a1e3c4171ea90ebe0c5807500ae00141d7806f1e26089ca6e8ee0839b050c3058603039a175c2c183c71dee1d4434343c7839a175c36383db088201d40528057031602c435a87cd0e960bbc06d83c701023d4a1e3c6b50f9a1d2c35987df0eb2180c30585830882050c03a83c728da3be4a1f856b08063c96204841b1de253ac7384ef98882050c301860b0b060f1c35987df0eb201d47b58403082e3d6a1e3c3c71c150bbe1e483cd07420ea426f943f1ed507360a1860b0c0607347a78ef7031a0bbc777c6871d03160c3a8c56b1c150bbe220814300ea015c22d8f4b07520bbc1d5d4cd02950bbe3a4874b0fbe1f343ac86b5080602c420d82931cf253ac78741cd87b611042308075014a015c0c581cd0d8e117c05886b10fba1d8c1d582ef018202f409487510062143c9f142ef80ea062c02b80b10d6e1ec43c180bd02861974a82940f05de537412784ab1d3e070471f8ea087571ad43e6874b0d661f7c36986b10fba1d8c0c580b9017a0f6c220814300ea029402b83c907420044208814f082a059c237850f037107360c580c1017a110403a80a500ae19741d581cd01620a5414c8f031de212ac1278ea1005e04a23a8c0b90182183c301812d299206f21d5c45b031602f41ed844100ea015c32e8e8101620a5414c83ab1de20ea4a75824b079239c4128875108365304a3e4e8180ae1acc35a87df0f9a1b4c3a581470791073622d84410d661ad43ef87cd0da6) (ReplayFast.packedGroup 6 0xbb403a8057039e00140f994e111ca02c435987df0dee1b4c2b481511e9a115c2ed85771ea105460a3814300ea1974197891102a6054400780e502ce08f4128825504a6521474c8e7f1dca175c02880b9013115a6a708f1708ae176c2bb8f1a8acf516c78443ab8286548a0f9c1f31df6073c0a1822917250cc603f80b10d621f74383865d039a1a3417481c12a2e093412882b483e7051c176807500ae07cc36380b10d6a1f3437681cf06620eac1978ef70d0e08a42b5941a8757050c65e4331828e07cc176807500ae1b1c05881cf066238f47784331828e07cc17686c70c06182c2c181430ea2001403a805701621ac43ee869b1e2107ce0a381f305db062c69f872c83e70bb40f980052a3a073c0a1807500ae197405886b30fbe1b4c37b83311dee0cbc488815302a2003c0b3823d04a209541298e71286a3b52198c6b50f9a1bb422b8057045217420f9c1cf028e050c32e8eff03e63d32176d485039e051c32e8eff1e2e3d3414c807f049e092c0c581c104a20bb20e7c147000a050c79681cf06623c9c0df8ef31e6619ac30586030cd219742b585831c1234dc5c782271db608cc2cf82391e52305c9d982848663073c1aa8147000a3cb42e384571dad073e0028f27000a3c8c0c583310286165ca7081ce866300140a394851e59073e0e78f0a828f051c22084450ace3d5a11dc32f05e232d20f9c2291dbd0526114954c828f051c002814903e60cc47a241f3847607ca176c07500ae02c435a87cd0dda050c11493a704220ba4a8b423b8292051c2f08f6283e700140a481431e463ccc11d800500fe4f947798233053a062c0a1807500ae19741278edb0382089ca1b868c8293051c052865d02920dc40f983031e6d07ce0028f270bae029432e837105d201d402b845d1df63d84114828d031a51c4058946b1e2505260a381430cba0524a708e7a8293051c0a485d7000a01d402b845d0e5a3bec7a48299045202c435a87cd0dda533477d8057283615a20a4c0051e4d051e00281430c16180c1d58147037e3d142c185e10ea23bca0a3c147014a3aa41d5814929c2050c00281f2829300141d58147028601d402b86c705da02c40c581490d0d0bb636383db014a1ac435a87dd0f9a1a6c3a586ed05da14342cb85e1281e017c05280571e12503c114806f0006550410845978c06182c2c18ef30ea23cca1d5c1470bad073e03a8057000a547405886b30fbe1b4c1198143014a1974a71890d02a603840758f04828f00140a181cf29c2051c0df823b0756062c2cb43ab828600140e794e1028e06fc0f9c23b27360f6c03a805701621ac435987dd0fbe1a6c36986f703e60eac19785978bc21a1a1d5c14300ea015c0a98001001e01bc155823c84771974a718d3883e73c2c2f08f1c828f073c052865d08ba051c39686e527f1051e22d845d039e53841ed80050286029402b865d028e0dc41748303061a07cc1d5828b060a376c11d8d2a87570f6c03a805701621ad43e6874b0d863a047a183ab28f10c1679784ab1d4907ce78c8f151d460ea473b84ab0d9253b41e4414788b6001403a80570b2e116c0e794e1000a01d402b8f0f1e160a3c0a341cf87b6118400281430c16180c0f98583039e1d1c0c5818d0d0e17847918ef31e5e3bbc2b584591c12167c1824eef80ae3bcc76d8eef0ad6089c3474747800a07cc0e78075014a015c32e80b10e8e1ad43e686ed1e020dc47a282e928de5532780c00503e6073c3a383db046600140e781431e023c94a918ef69e4b01d402b80b10d661f7c36986b10fba1a6c0a1814104523cf4037856b00021a1ca7c81529e03548c79141cf8d8e073c7a24747800a07cc03a805701621ac43ee869b0e8e178478847479de63b6c79981c31c7d07ce1ed8005014a015c32e845d03e602ac0c6872d1e063cbc1b6837104520dcc17485612a563c622b0c0bd0cba093c12581c104a24d6a0f9c45d000a01d405280570cba15841b882e903e63c0c7978229051a02c4a358f0083e700140f982330e8e4fbc1498ef28e8f07cc052865d0ac20dc4174836d08b601d402b80b10d6a1f3437683ab2a623bf21d5c07500ae02c435a87cd0e960eaa0f9c65d0ac2116c05e83db000a01d402b81f3049e00bc0e98f011e4a0a3477e8ed5007a08ac037869b0fba1d1c1d54f258182001405280571de63ca476d83a9007a089c037869b0fba1d1c1e484ab1e0b04a47524f01817a19741ed80a506da0dcc0f9824b04a2116c02b80b10d6a1f343a586ed1dde174c9d3855f0452052c77e4eef814a19741b882e9017a3bcc76d8227282507ce7858ef1051a07ca76fc32f16b1158622d80bd07b6001403a80570cba3bbc2b0824f03a63c0477b8f231dbe0a34114803d04453c06002807500ae177c0a34eef88b6001403a80570b2f54740a3c1470161158600280751e163c3c778828f03e708a4a668f3c800b0294002843d024e07cc2eb950907fb39bc7b041f3824e10f422381f32a92175c9d741f383e63d92093c43d088210fc0f98f5c800b0ff4002818b278e15843964005a78e049c00294e102863c4c203d5231e910d767b1835b88ae3d7a093c00529c2050c052812706ba175c7a285972a1e14341ad435d824e0014052865d06e20c3417483fd29c2050c03a805706ba3d142cb950f06b6115422c8f171eca0a5c20343c7878e))) (q (ReplayFast.packedGroup 6 0x1b0c2ed859f1dfa3abc2038e968bb7015c75b8e9b080e3c222cec43d017a015c1fe8ef11d4601e417880b1280e519a2ccc0051d8d15a61ed80d1087a02f402b82ed07fa3abc74b8077007604c49d2432b8c1e180c093832b27520234060865d017a02942b3c165005e072ea7d821a811b197405e80a502ca00bc12780f101c24ea400281610c1e180c18d808d08b2072c280c18f1d6e3abc253c59f1d45072e75580d1087a00140b080570396136c03b80b10d6a1f34361856700ae15ac75b8e9b080f0bc4a3241cb8c06182c2c180d1087a0bb477e84a71d5d02369d4860f0c060c6c30585830cba02f40528165005e093c75580e100624f140b380d108c210f4002816100ae0d6c22f8411082a101c0e5951100ee02c435887dd0d4a32f411c808d1c16172427fd3d91d05101e301860b0b063df47818eb50ad6129a0e5ceab07b60344002816100ae101c26d807701621ac435a87dd0f9a1d8c3a5846f0f6613dc75b81cb1e11136e78e856b1de1101e301860b0b063aac0688057095201dc20344a99de23a8c253c2f11a090cae068843d017200140b080570caa38dc769829d09b653849f98ebd290616742cc845906b63b3c05886b10d6a1adc3ee87cd0f621d8c3a5872b0f061ecc9f484ff0a020cac28884a9094e4c8226dc0051da60a741ed80d1087a058430586030b063aec2b585692906116426d8e0a8ad3001402b94dd29d63ae473682270cfd136e0028ed31d7615ac301860b0b060a740688461087a015c1ad845f1d9e264c203c0b10d621ad43ee87cd0ec61d2c26d4127800a029432e94850802049c7618f4d00fa05940118f53000a5274761865d00fa02940b280f11d2604c4a448057087a116c22e8f4b1e9e3d241d485da824f175c0939485000a15a42038ecb1dc24ea4a878eb08ad3001422e835b087a030405e94850802029402b865d08123b1c03b8295275205940588ead01c203c435a8e950f9a04c436181210ad20bc477d4407800a117422d8127080e3b247b493a92a1e3aba203c40729c2001422e835b087a030405e94850802029402b865d0bba4ea40b2802f01c203c410e855f02960bb43a682950f623c647518e8d0d8a1d1e25583748bbb101ca70800508ba0d6c21e948508023af414a832c880f001422e835b08b610f405e94850802029432e85dd1dfa0ff47648f69053201dc20345dd800a11741ad843d017a029432e85dd02ca00bc1278747052a0a647784747a90a1c1e200832c8bbb001422e835b087a52142008ebb05320cb2093d48508020014052865d024e3b0c7a6807d02ca008c7a98005293a3b0c32e807d014a05940788e93026252240b08057087a116c22e8f4b1e9e17747a4456180fa05940118f52824f521420081270bad100600280a50192034473f93d91d95049e002845d06b6116c21e80c1017a049c14a8077290a029402b865d01621ad43e686c3080215a42b08ecb1dc24ea40b28eb101c203c4372c4ab06ea3a622b4c005014a015c32e8ec727520594756802f01c203c474a8131273e04822b0c005014a015c32e832d1d923da49d481651d5e038407884ab06ea3a5a200c12700ee0a54002845d06b610f402b80b10d661f7c340845b017a521420085690ac23d92200c077000a058405280570cba3b1c77d8f5d02ca072420080e101e2005401d8e948ad3001422e835b08b610f405e80a50cba0cb47648f691dfa101e9d481651d5e0384178941e824f521400280a50ad2101ca708f171d7a049c03e86930d73036c7744693800a3af49d48ea30cba01f4052816501e23a34098803b02c2015c22d845d07fa3c6420485dd8802176e1ed84ab00da0f242cdd3c90d35165e00280a50cba3b0c78783ab80fa0eaa203c5d70ad2001405e845b08ba101c20483fd06b60a642b0456981920344722456180f210f4002805701621ad43e6874b065a3b2c77094cd2752505c7584409800a029432e8ec707563c4a203c005014a197475d83ab1de10ff600280a50cba3b2478a83aba82a05921adc18f03263ad49d48ece865b5334176c05700f21a4c0a5429188ae4f0414841438f82019639d873906fd00160a1800514a601945c941cf8a1a3d3a0a8c167036d052612a8bd8828f545c6b14005800a051c0a4950902a2081422783fc82a30014a8481471eea3dc42278e6e8293517c002c0050286073c0a882ed037e05245c942f380ae08a42b042ed82a2051c052865d06e2073c176828b05e6521417480751dfe0c342eb8eb106b63b840758189283d0bce0e782ed051602940a8865d06e20ba40a3807500ae08a49d686ef0f0a1ae4058818d1dc2175a176c1cf028e0544a4281f3814a19741b882e906da0dcc02b8f1700fe4f949db824f1dfe09440e08229051a4d6a0a8c14305e6101c1798151028e0bb403a8057039e00140f994e111ca02c435987df0eb21ac43ee86a502860cb47a6868708123d2c04093b308a6177473c432d87560bce0f994e11e1a3c4c17981f329c2051c78b8f0f05da01d402b81cf000a239405886b70f621e0c0308143014a0cb499a812d2a090cb6a7083070a1a5442179c1f329c238ec0a38f171e1e054478e82ed00ea015c0e7800511ca02c435b87b10f061acc3ef87590286195432e845508a60bcc78a85010752100c25484a71a72383c27f85af065a166c7714151828e) (q (ReplayFast.packedGroup 6 0x4ea475581cd00ae01e410a80b1087a112422593aa842b00140b094e100c2015c35a87cd0d863d8c2cf939f28cd08160e68599275208140c78eac840b049c0e581cd0d8e166432e807d014a0594078832d275208142ce8f26840b072c3638127039a166403e93a9065a19740528165005e038407885dd0c1e180c18d8243042a1124225843f040a3dd210ad48f04a201e432e807d014a059407880e1278a059c19693a900ae02c435886b50fba1f34352869b0d86176c14d8215290e3a847458087026239c4035826d28ed085603c805701621ad43e686ed0d621f743528251000a058411493a70b92545c346821507fe000c0e182f101163a7c1368e6a8537015c7528e8f080e3bca121c6c50ac615820e6c1cb024e00140b081cd29c20cac9d4832d0a020cac32e807d014a059407893a91d564ebc02b829b05da3c547578e9700ee00ec09880b10d621f7434d806d07b6090c28e850885db02942868eab00ae01e405886b10fba1a6c00281612752197403e80a502ca03c49e2816708aa14741ae835f0b3e13fa14dc32b0cba01f4052816501e203849d493af000a058402b829b00f202c435a87cd0d860bb4200859f281e0dd474d440180ae3a343a38f1885db129c75b429b80ae3c547578e971ed201dc09884ab1c8507360e58127000a0a6c0e6835b0812023428e41cd824e072c363829b0cba01f4052816501e2038401793a9065a177428681cb0d8e049c14d807d27520cb432e80a502ca00bc07080f10bba4ebc02b870701621ad43e686c30802072c09386c705364ea4383865d00fa02940b280e10c1e180c18d832d275e0bb4254948f04a20732383c6030c16160c03c8f6b1d5e3da4a1f84ab12b1073611486030c16160c02b8759274e15aca178357039912a679495011d4a0c1403c945885db0a6c03e93a9065a19740528165005e038407885dd275e015c17684a90ac23ca403b81c9287e3cc22eec65d049e177214dc6030c16160c0028ed31d7615ac002829b1d7d15a675685691d29167677e8eaf1d2e08a42b4c2f102621a82204c005014a14341ad432d814a4f64a4942ed8752111c03c85df0cba01f4052816501e203849d4805701621ac435986b50fba1f7c3e6869b0d021b0c37682ed065a10067508e8b28ae0dd2196c65d00fa02940b280f101c24ea402b81c9002a00ec7478e8504520bc49d642ed8cba01f4052816501e24ea47858e8d1d460cb477841cb8bae049c00280a500ae197405e80c1087a115c22e840106b6072c9d48165005e0384078824f081e0bb47938f5d1d5a3a5403c813101621ac435a87dd0f9a1a6c361944302424e7c77d42ed824e197405e80a503960594017824f081e03c49d4800508ba0d6c22b80c105da08742af85770811103ea8e88e51e1510262b48f7286bb100402b8e8d1d463c5c01d94b085db197405e80a5024e072c0b2802f049e03c407093a9000a11741ad8457080210f402b85df0b3a01dc05886b10fba1a6c1ae82ed1e523bf4757832d1d2d0d762008eff1d623a64796832d8262510a176c43d024e177c002845d06b6115c38341cb800a11741ad8457080210f475f8ec91d963b1c147832c824f00140b080a500ae197409381cb1d865274343807d02ca522401880f11d2604c41768077052e167c7a584131e9210f4229845908023d347a783db03224e92176c5970397049c052866903960bb4a70835d08120cac2308081081e54b477442ed85da072c052835d0b311b1632e807d014a059407880e1275200140b0805700f2112c2cf8ef11d1a3a8c09882f102421b143d886b701620324395d3d91ce51586002835b0cba01f4052816501e203849d480571e3a3df42ed80772a121b143d886b70e5602c2176c1cb014a143430181270c16160c36381cb000a029402b835b05da0204209803107424e2c7628ed328720f5c22783cb13261d2c3e686b50162032420093b31cd90bb609381cb014a0bb41ae85608eb3197403e80a502ca03849d4800506b63adca078f0905e25164395c0c909fd1586301860b0b0600140528ecb1da63aec19580df0ad601fc4c880c485db049c002835b0d8e072c052835d01a24ebc0028ed31d763b242b582ec86bb19742b0432b800a50aa0e5c32b06ba030409394e108124ea432e80bd014a0594017860f0c06072a204c00502c202947658ed32a92520a1aec0050656147405e8161014a1974204835d1d8e0594017824f1e26167c7ae95491ebd147605e800502c2029432e845517c211647658f6502ca167c017824f1e2d102630181270c16160c1958005014a1024aa48f751d963bfc7b8856b27523ac42558df6881300141ad81270d8e02f40b080a50c1e180c32e84092752059418d802f01c203c412785dd019212a427f859f27b239f2254c6030c16160c26d84a8881310f405e800502c219747698ebb1d92520c03c94dd29d6093c75c8e6d0382032471f432b887a030405e8127000a029402b865d01a20cac204835b0a3a538475585992752059401780e101e23c4c7568e9500ee04c4058867f84361ad417494028a3b0014195840906b6049c363867e881302f400281610a3a1164204859f1eb919fe068843d017a029402b865d0b324ea40b2802f01c203c41278f131df63ab474a807705e204c49ff45dd887a00140b080570b3a01dc05886b50f9a) (ReplayFast.packedGroup 6 0x1d40028e511cc2394c72a805b01a610fc19781c901621acc3ef86d30dee08f4128825504a6391c727807b009e4e8406a8e49013203940b3814c814b001472c80a50336183c30181cb063600147288e4b266e0bc467841cb832e02920b0c00505e2392a0a5c0051cd10296052812d800a3932052c0a5024f001472c40a98b92341a052c18b00ea02a49d794230cba029403f824f004a092c12894eb29ba04b409380df08aa0312096c0a90c06182c2c180051ca239a472e93370ea102a60028e4d000a396403a80a9290a029403f865d04960944a7594dd28462454093c0051cbe00147288e611c9e391c14c804308360334056d431011502a60548ec329020d6a054d4810e5902960028e590c0602a43058583015a029c30780a50636197419781271dfa3abc7b5943f05e232e2093c0ad0152029c3078603014a0c6c19780050cba39447258e411cd102b6054860f0c06029418d8f0f1de23a8c178860b0c063c4c2c184db1a0902a60028e4d014a002ca40860f0c060c6c002865d1ca2392c72c93370475029e9fa94c4814b036c02f860f0c0604b499c8312811b1374002865d2a363962005ce53000b002c9e3808d000a0734005408d8016001405294e1011a090c9ec93d3014e5044a519444814f00140058243037e0294046807d00c24f1432e836d06e206bc062845d061a029c75281911e5d02360058005014a19741b8830d29c2029c9fd94810655001600582050152020404680a7014602ac0058005014a197475d8ebf015a3af41b68371049e0dcc174803305e6104a056c08d000a3afc75d822901523b1c05380ad014602ac005816100ae182c30195331e8a160ca1c93e71646506c9e9868f27660f6c76540a9839602a2057c7b10d7d02a604680a7014602ac0058005014a015c32e8ebb1d7e08a4054807f276e093c128836d06e207049ef40a98452001476480a70016029432e832b1d7a0dc417480a90dde175c2e9878508ae157c3a78ecb02963b1a053c00b014e02bc0938243039b54cc0df40af815e002a093c1cb014e0234005800500ae182c3018ebb1d8e3afc114828d039a3d142c1844f0ad622bc43d9470814f002c05380af839e4f1c19640a78016049c052865d06e20c341b694e100c20854057826d00fa4f14a3a8167048606fc9ec81af27a60314148829b014e0a2ca088e8d03e61a4c15081311389029e053800502c23a3c7858e751e4e3cb401d8131046a0f6ca6d429b9d4a0a2c751426d8016001475e828b296d08560058127014a19741b6806100ae085403e93c502ca51d407081af018a10f413680b100ee01e41fe426d8016029432e837106060ba402b86b50f9a1b0c1368e91024109b600580a50cba0dc418180051d4d090e9e3800a842b002c09380a50cba0dc418180051d81049e005860f0c06049c0e793a9065a52cca468387062d073e067800b000a52da093c00b024e073c102d3a92881073e32e800b014a0db40028ebb051a525475f4127824e072e9d494410015049e046800b06aa001475f8ec91d76049c21e844b1dad049e11480051d9201e400580a500ae197405894710d6a3af43e686ed28760dc2046c00b000a029430786030cba0db41b8838729360c5a005c005014a015c32e812700163b0c791949d00fa4ea40b2832d005e00c407080f1011a3d2c2098f49087a116c22984590b2e093c9cd86871e9e01dc0c882ed01610236002800b293a3b0c32e807d014a05940788e9302620384011802f024e0cb40b08079011a3bdca708f0f081e167c34381cb039e0644a408f4e839f015c10a80b08397111c7a4408d80f20014005949d1d86197403e80a502ca03c47498131278a059c093832d29123c8ca21869d0fbe1a9c04681911e9e34fc9ec8e7908360222046c12700163c8c002949d1d86197403e80a502ca03c47498131065a510c34d87dd0d620a3403c8057016210f422481ce8017049c00280a50396002c03094e1081e54cc0468081000a029432e82051ec63c9c76381650062104c22985e11ebd081604080a500ae19741218205278a0594196803101c203c42098411087a114c22c826d05360bb4058807700e61caa176c0570d6a1f3436185e11d621b947b8429b80ae3c7475b8e9b1eea01dc01d8131295909b60b3800502c23cbc75283051d1e3c2c7969515007604c403b83db0472536c60980971ce9081600280a500ae3afc74e93f31da6033c22780b10d6a1f343a5820509be0e8476283d7079212ac2868ece848702949d4820509be00c40944205800a3b4c75f845327f9002e0e58005014a002c046d3cb06b5002e09385df0396020400280a50cba002c7938ec71df6033c9d48165045203c42b4400b824e072c2ef81cd0102029430786030cba002c9d48165063600c4209808d08a611647588eff1ee20bc42558cea8017177c0e6800500ae3b4c75f8ebb2872113c06782291d8a0f5c79e868f0016084a0e6c005014a015c22d952f09be00c49c58ec51d7e3b1c75d8ebd007e0f5c067822900de1a6c3ee86e90ba1072e002816103960814a70832b275214040e5820529c20cac32e807d014a059407880e1005e049c19693a91d56015c0e68eaf1d2e3c540988077048602c421e95090a1a3da2121c061042b015c33f41cd83960814a70832b0cba01f4052816501e203840178127065a))))) (q (q (q (ReplayFast.packedGroup 6 0x51a4108478d81be0b023c2c02f02251e0e01c83e1084601b4a6c80888ee30db41b7834d0ee11dfe27485688eef0e34a61477581b611fa3b9c32f031605323b8c2d326b11dae1d183c88ed311742ec476385c21c3c39883768633035418c4761816e0db213dc27d04f619ca3afc55f0b250e2e1c586728bb7176c1e0475ba6ca07ea057c0af0a391d6601281fa82a3033c145807704aa00e40a847578d3e01ba3aac5610e191d4e1d183ca850706640db427f850619c413f47518b6616623a7c04f01aa09ec3a5c18101311d1e2e886c506f1136e03593b909b51d162ce86b10a291d0614682250e7b032c02182590e2d1cee07781288e730f44269472f8c92164a18cc483060a11fa150c04d02fa0a82188c3110c120c62395d42507951a0e03c86828e4b01d43ad471780e65032056c07301591a3602d868c8d1f0174347470980ee5352383c0d11c710bae14c82ea8e0b0174a37470380a24d7237fc07328f91bee32d94528def001499b46f580a207ea377c3e526a101be02b806e80d7015c035406d80ae01b22d2c6570b49169e32b85a68b47195c2d145a18cae1682272c65909c9138632c84e0829b01d40a6421180b60842045c073011508fe03b823e829f01d40a7415380ea054a1e5c05d0795021e0398086880b01e420243c980ba0f221e7c05d079d0f3602e83cc842f016c10b421380b6084a092c0590249048e02c812282430164090440380f2100a044c07301110b9630e82e485c7187417142e78c3a0b9a170c61d05c118de30c863689cf196427344e38cb2138a19bc65b066d0cd632d83348c77186431d454f8c36153a2a5c61b0a95153630d854c8ddb1f543bb46e98faa1e82373c7d50ee11b363ea86cc8dcb1f543cb45998fca1662371c7e50ebd1b863f286fe8dbb1f9436e45078f9a141a369c7cd0dcd1b463ee8edc89ff1f7427f46c78fba1d5a362c73b0e711b0e39d87248d7f1cec38b46b78e761c1235ac73b0de91ace39d86e28d631e3c3c646ad8f1e1dfa353c78f0ee51a6e3c787548d271e3c37046918f7e1eaa344c7bf0f451a1e3df87608d0b1efc3a946818f7e1e622b0c7ef0ac10ec63f783b08cff1fbc3d2467d8fde1e72332c72f0f69180639787748bbf1cbc3b445dd8e5e1d12247c7b1091d14063ef85008bb71f7c3a045d18fda19922cec7eb0cc916663f186648b2f1fa433245698fce19922b3c7cb0c01158e3e486008ac31f0c300448f8ed6123a1d8c73d0761005634880148a3b1a2400a45078d0a0052280c681002913fe33e801489b703ac02c93da89531874a4844a78cb2534a209c62b2711104606e933e814301ec050409d80f6027210dc06104351036040840c88130204208421f80c2087a10ec061043908860308220849f01fc127424980fe0922123c07f048d093603f824c868319741a0412f80be04ba04dc07b0135026603d8098813f01ec04f412980be04a21a3c65d068d0d0e32e8342867f197419f40fd80fa03f20afc07d02bd057603e815c82c701f40b14407800a3992200c0051cc50ff60028e60876f001472e4375800a396a1afc0051ca10d760028e4a86b7001472343318b7e19ca196c53f076d0cae02f93bc861b1c4c183c7bf0e050c16218852a85e70e6c33985bf03fd0a8606a807b013602640db82a10b860d3c14042ed832e5172150c0d500f6026c04c81b9036e170c13d850682a308fc37b86fb0fbe1e1438486ad056a021c1b981508537502c37b42918cf20d3c989426d8b8610ca121c19b0a3e06e211dc19b0a19073e32484d2839b147c9a1416581ba11fa0a3c149008219741c394cb06d902c63ee86d0811b01cc06582590086021a020c147011a001472f8e5900f206549e2817302ce4f649d480051caa392ca318e471c920a3c02c818f0082059404386a70fbe1acc0e780b11cc2112499a8e6482cb00141288255291e394a0a3c14700c202349d4807d0c1e180c32e81950acd051e046807d0cba06540b2802f028e19741274147811a4ea430786030636001472c819527b2050434c93a9028e05260028e56828f0e5c0a380050cd2394472f8e4b1ca60bc41ff859f19ba39a4a428436814f07b498e408d811a53840a480a70ba615dc7684149824e09b4197824b011a5384002866b0cd2197472a823b0292090c5ac8d0f05522f6472b828103a20732121c00529024cda0a4c08d0cd6199c1cf81cd003a052211dc0051caa39a4121823a829353840a480d500f6001472a80610cd619a432e81cd03a2393c140825301322f640d49345266d07360028e5d00c2197410d83072902392c99b8ecd1cc905260028e551cbe19ac334865d050a391c0a48255266a2f745ec8437039909b604694e10015092e06d82c1039700141cb8e56814b0014733408d825a049c05281cb011a4cd40a5823d847a0812121d335047b0014a00423b800a394c99b9522811b0294002808d1ca2081410a8005266e2e4ca739460846b001472f421580fe19ac334865d27a2092a0e5d4730cd219ac052808d00fe1974125824f03a60a2406a80250bbe062c03a945f018a115c22e9423040a197403f824f03a60014728933727e25184a668330811b001472f81cb00164cd4002808d1cc90526002865d266e05247234205800a39520f9c6b70161072e05281ca839f10fca2a41cd87fe2f5a0e5c5df0316) (ReplayFast.packedGroup 6 0x20d641a905b082e415a41ac41b083e452a403c80705f604bc05e80bb06e2142c03f807d231649f419788350236449241ec97709ee261a403c83d11de23cc44a8ead0cb613a447584f7100e22dc25c861d11ab398c28b483d85f623bc0d9883d028a225403f807d22ee08e447d48d18fa218da462c1ef0951230e1ff930691770a7c13048a98fa21c3ca4c48a785c6226635f87db0c6922462d4867290e713cc276894290df1704339485f8b561fda426c07b00fe0a1413f85c11d6d212e2a688478d021c4a41cc2c5020e0b8a41bc2c505c52096311861f11ed1c4638884a8903b0aac41b48038fa21c3c25442fb85f60c8a3fdc6230fef18647434335817602041b8804085f704bc0408019005619dc10d82fb06a20e5c1c481b300820cd43fb88bb10b21fec0fd8891100607ac46b88db047219cc46a80bd016601fc2df88c5090211ac1559238900701fc40147fb87120e5c1a8807f0ff6394a3fbc08106a20e2402081b3072e19dc03d807d0c3a19cc0c285a902021fdc3fd8899114e22a432d949909d21c423fdc01900563b142e082008fef16a4162861d003200ac12881fb05c61c4c35f936d0d021fdc32c87fb0ba120361ff85a090073b2c401832f233e3f5c11491b4900746ac88282f123351fee040807f09d2244c43981e91d9625fc26c823923591fde2d4861d122221bc4b4865b03d215a427789430b7e25b44b887158a66153237dc3ff09c10cd647188b711e61874163833505c61afc32d8081008219cc47785a91d9d0cd603d807d0202061217dc02b043604bc17d83350df6201c08388b68df702cc33b80bb0e2a200c40687fb104a051440e87f70df613340dc47f78ff60064015807d21e63e9c1058227105a43c4880858504011bee05e80bb00fa1fdc37d9171094614348b946fb85e2089c37d47f780fa3ef417883891f891c5608388bb10b223440a287150236233238ac07d21e63e9c105806911b2104c461433580520064089883d0fee20dc38a849e85f700a400c8113025e01fc03e8335107a21043fb8839059a0b8c3868719108e0b3417d4715909602f405d84cf099a210c4238505109a01a408d84f71f710cd60148019022600ac10d812f0e2a0cd4768880c866b1c540148019022600ac10d812f066a217c485811b21723e54114839721790cd638a80290032044c19a471591c622dc16382e30e2a1a4c4a884ed11dd25460b6814511dd0bee314811b1dae0bea19ac12f0056086c76882cd00fe01f476a82e30e1a0cd476b811b05e225440a290c69daf42ec19790b49dab01f446888cd028a046c85a4335859a1c64a288335028a25443e3c6290f8d3b46166807d1006209417181450e1a42d4863945105e20cd2767c4e90ba13b361ff85a69d9701ec03f807d20c6459412a91669d8b01ec03f839704fd3b0e00c802b03f504be05d8029025d3b062cb86950bc91ef63de85969d7f165c340854a9d731a442d14eb7803200ac1004eb591ca168a758c65b0b313abe2da859c9d3f1afc74f4ead8b6223ea21bc483086d3aae16393489d5300e403694d90dfd3a9e05982bc9d4b1a542cb4ea38c3218d43e88ea18f2a16642fa854c9d3f1f6c31b4e9d83ae08720eec1dd03be185a74dc66f0cce0b6474cc61703be4d6274bc7790f12145a74ac0770516527a749c50b016e1202748c39705713a3e06780d123753a3606d819901893a2e1cb82ba9d0b036c0cd80c49d074a1c1f0929e86d306641c683689d030e5c1c4925a9cff16cc7274e7ba5fa48dc2b592de9cf34c6c31b4e77855a4cba73ac7eb0b4539c62f38e6f8d2a1f5a3cec79d1cde04c409b915f0b3e448a737ce6f026a42ec2cf90c49cdf43542cf90ec9cdb19d4735c31f0c9d100e26e84029ccf09547334e6987ca0f848a64e67810e52fc7444e65831203ac0a64e638d621672024c0490215390e02c8e429cc3150c72fc62f0c2d0a6e14582b505363a2272ec55b0b7e17040504e5b833a03dc0974e5986da0cec3b84e5781ae027272ad36d0e65394e140828502ea09ec096800b065e049a728c36305a60cfa727c5310a99393633e87929c9719dc3394e498dba1e22723c6110aa9391630e85969c83165c34a85ec9c7f036404e4e3d858a1afc1704e3b89d2145a71cc5ad0fd938de2da85689c13183424e45a58b621f8433f85a49a7f19e42964d378cfe1bf265cc7890a29305e3ec863497c311ac2da842897b3044424e4b598a8214fc01a49c5a96a0de24c8c1b1035603124acc2ad04c124561a58672921b132c24b48e58d22165a457c5d10bde18d243dc3490ce51fbe343877c866f0b1c19b47ed80f201dc3f347eb8fa61ea23f4cd110c691f9e29985a68fcb01eca2447e3803607ea3efc6710865158e2b786890ac51f7621d82ee8fab01441004193832606243ea4193832643e40c8918c8327063c0c5819321fd1f560c6818b22891f3606880c9019e42222cdc3cb0b3601ba3e5c0cb083e011405647c98f92499c1f1925c8f930f5c1ee92608f87115c2ea415d833a03dc0ae47bf8b8610e23dac0b90bad1ece06680450846022a3d8c0db0f4250623d5c5290ce51e960d181288e5f0fac39747a38f46110c22692ce8f474b9422092d28f434e8413c87968f3b1e74098813722ad1e76860813521d51e669d0817d04f209dc29581bb0f2f0e741ca86728f1f)) (q (ReplayFast.packedGroup 6 0x3c0477e937f0ff20fd440988e71dbe24b408d915c8ff3254477e937f1e0221c4415806100be1fe440988e71dba265474391188ff33bf49bf88710b16162476e88050ff13b764a88efd1e0a21c40308017004a3b741008f07234a0e5c11591fe9e0f089c114839723792546780895110553c164388edf20893c06438882b1dbe3c02781c2b120153c0682283db25b9209e236882692a311841f7886490e33bf49bf882b08c22544315893307ea18fc4388edd100925469bf86770c9624cc4a888708ec70b143b14eff85620dfa4cac585132a23a623688e89def12948814ee380c23fbc770d1a1045647ea76bc06107b20f947f74ed180c23fc48d1822b23f9399e3aa82e0932b16142c5899492f70894113900a92f3211c170495587460efa478cf9702663ea2414c229026e432a400cfad02663e6a3fcc8010ff2018400b8025040220a40f691a491a7018402f88d31f5604dc85c48d380c204d40998f989193018402f897a90e3018402f8017004a24cc2c58201119221c43fc8801105207b488184a5234121c600b80250402018402f84b911e221c44698979023607b488148c9802e0094100806100be206443588c912aa07b44bdcfcf026a440a4a8c5891cce3b8a499c9511266254c261892c926712e425e893292a3209c40984b5103123a6478820b12f520ae76f8ee112a2018402f8017004a23a4768882b22ba48d477e831d10b6089c97c91e90402162c777482b9dfa018402f882b223625444748ed11dc219dc18e8e670c56192c2c48eee9ccf201425c88f112f6082c43848058ff2399c402482b92a223a47688ee100c2129409a92291dae19dc18e88270ff2201425a820b1026104c4154ed791d2129496b89511da204d43fc8061245208a43c692689da3017c8228fb9094a40d2474c9511dc23bdc7688efd063a23a41c48ed69da325447708ef70182018477e831d103221ac4748069041624b44ab862b0b123b4277ec0bf1df702d40de4ef780be018491a8ff522363bce09a88189de30ac44924ee192a23b7c7704eef80be030405a848325de456c96b83dd1dcb12944964ee180be018495292a1252644f490784a51dc218ac3168ee392ae23a4105886a9dc34a94949805f227a12943278677124a1e3443582b124a93b7e06080bf0a153b7606080bf00be3b7476f81350a1644f276fc0c1017e142c9524edd818202fc285901a92a3030405f850b12a13946098913892a3133c41880bf016a017c4a886490c8206f418e891322b6394442d4951899e254276dc1bd06a206e276bc05f1f720bc48114ed5a03644f409890de9da3175c2c049158cba2452765cecb0ce53b3e112900c9d97005c01285bf0b86080a762c70f05c525764ae84ae9d5b0c7442d4e87823624b2728c017004a3944100898d2082018403488e7126e082c9194e67841620aa729c0b50581394603090412466089c8f2485b8ff221ac08d885a933b08a411391b2932b239c1058936931f17042ae498d80c214f42bf497fa02625c6114924e92db005c012820092bb1db43c34951a542244e06080b509051a36146868c8d1f1a3c10947678c2218540f0475785a61c261a583408db3067409446d787460f541e446ab88de1d5c3b3414d818602e40de400f83b2086a000c32f04aa1aac0a68001001e244a355c6d90dae53fc35587090006021a48fc34d0ce5244e1458e6692230ed430b490b831e049247ec0510ab523ee2cb86910b411df6348877c91ef04a418d48f58692394236dd0cd219e129485b416f8db605ba43dc65d10f522de2dc88b691e719e49aa48ef8c5a164432548d9899e125a46bc5330a9522de1de854a911b2234340854d0be217f431b937b05c9223638987d705ca220e2f9863690fb1ee42f6482d8a7a235a412c66d0876149424b47118b9214e42d0437186a6170c04b8284866b16ec0f582a904c904be4468825025e23dc19a88f506e239fc0f688b686e32094097833511ea16cc47b88f30cee1e543dc8807069e0bec05d8371073e18f614f85e6866b201c33b834f066a21ba2b1d28d203e0f5c94b42dd8c3a1c42097c12f05f60b74416891f017601fc03e895b0236448487b832f06e244c216ec91f059a0bec40388250056086c32d834f066a02f403d802900fe189c105887d0b82175431e828705ba23ac2c585510c2e121c44185c90a723c1c2b1488392763fac90283d7240d21f610582fb104a21f431ec0bd0baa0bec48f88250056086c09780bb00fe0dc4441863d11de267446c85c923ed23be88a921b242a485c2e484a512b9236603e832f241a259c87984a522dd220e03f807d23ea45d4197921890fb19dc475864f099e1642412c91f100e0d3c17d80bd00f601fc43e858f0b8217541428287053e078c4124859a3e648242cf9212904b00ac10d8825131e23f44438995041617249094825904a18dc3e887d70e1e1bcc25488b711b24c0442c487d85f623bc43e80bd110617542e492ae91df0bec05e808100fe23bc91f929d0baa26342cf92ae91df0bec05e85d50056086c47792af11e7172447d48ef84164842475c6770c99238e2b488b5a6da0b82429d12923f20bc49254807923e201c45a81b310a60bec4bb814511c608e44ce48e380fe01f48bb48db899a193a46bc5870aa922560f5854e900f201c4b3483d88d21792403c83d100d) (q (ReplayFast.packedGroup 6 0x30405f80b5004e005c012858d0b7e170423f840d0baa092404e92cf25b6490c0a890a08ebf1d0400282f30a0a0f4402f928121c2451c0c88775256e034422192bd0c92257c0bf85290ce63a1c030921d1dbe4974114828d12fe1d7c1094e8780c2487401281c9038649048e8899584de1bd24bfc061243a0a3402a9469276250b474a80732482426413893a082a3167c0a8495fa57a254e324873890d714f42aa480f8fae18ea3a0c86b00d20f6c1eb850500be1d0478c914a8e831d0429382f28e83203c1ed83d7000a0f444a98e87017e02d4489874123a605fc0de839b1d95254e1e8899490d714141e882f307ae0f6c435891b89562062435c0c1016a017c790914a901f0f6c1eb850507a2030405a805f101e2064255886a901f0f441eb83db018202d402f880f10d711fc8a5480f80d23c64282469b84720cca1f3c69b07cd1f2e35f82e68eeb0f4417986a1818202d479045138a26404c1f192808a270f747a843198c4218d2179c5050eea0bcc79683190a263cc42898f4909ea0f4425086a11265144e27a805f206240cc7d990370a26128c4a986a18a5a19144af84c710310c6602f8f471dae3ce41f2914f24ca128c43542f380be0bcc18c83d707ba45342828ef106331414030805f0632489c350911686330bcc02f831922a20f8c8a343198a0a1dd418c92670d43128c4b143198a0a06441798f09000a0f4406080b500aa009414686a1026a439c0bf852b25720c64789847f0f7e428c968844904921f2c12a92448d430a341798229019e14140c8897f1e121a8448d82e91e46203a79bc63726f60b8a407c00507a2439c958817f1ea619cc1c4880f018202d423f85c31e6d3d4e05f867906dd25fe17987750a0a018402f897f252244ec9069253095621ae114886a92ff1414030805f07ba44d4903897f1e47128c43542f39ea63c24282805f05e640cc7db8ef18956258a179c5051eae1dd417949258182009c26f93c100810bce0bf83d1018202d402f8017004a11fc79183b7200a3ecc2518ef10ce6170c21888a3124a09241798f8c9e4712844b14ef18cf23bc2179c2f31e453d5e7d08fa507aa3e7a778cef110d53d5633c83930ce53bce25188188eeb1dd47798f2d0722394a78cc4ab10d53bce3388f190f2e1e323bac5050eea3bcc7a9d01320323d461ea90109de7017c7a89291226a128c7794f5187ae0f749434f2d9e5a3d3e7a783dd07b64a7a7a7d29107ca4a3a7a4cf0d208e0f6482047758a0a1dd41cc8e529e674af41f192de9e2b0f5c1ee92c88eeb13d41e887749e1b0f741ed92f08eeb3c6433980c1017e02d41cb81bd0a5a1dd42e182be8a0b14147868f151e923cca7a6c023002e0d4c0894f4b908e153a7a4cf4707ba0f5c29092c69e8f0f741eb8f4387b64b02799cf0d1e2a3ccc79ecf3907c60f9495b4f39a5aa0f8495c4f338a0a3c3478a85211e653cde15687fc90c30ab44304f35853e08a47714f33a5ba0f8c95d4f31a07a0f4c8154f2f87b20f54814417f8046005c0bf81129e5b404c80c83d9202d3ca681b83d5205d3c567868f271e2924de05a8017126d3c9e06080bf0a193c960128251049a3c8c7c182531f0d3c8e12a82591fa1249649282ad11453c56822903507aa40b2786c5050a4e3c3478a8f23207e0f4c8164f238a3e141278ec44100aa3c747fd807705261b443528595018202d401380170b7e17042a9809d081a3f647c5902704ae106c0454f1d804a09242e085949e3702d415e4f198182009c26f81469e2f40e420f8f909e2b3c34282851f20693c362828f0d07c20f5c293851f25ad3c4e06080b5085611fa786c5050a3e3c32788c89929313c3695d83db1ddf149c9614edd88fe24b62df85948a0b3b7428283d1018202fc49683db0a163bba496c0c1017e24b428590448a0b3b7406080bf125a141496e49818be60b8a496c92d00263c344c04f0f8fa21c3c41b4f0d8976254a76bc061244e3b5c9124f0ba5b20f9496f4f0987a2244a783c6351d5b15843e740098e9a50a49a6942d0012048a496c50f002624b47564f058e261bcc1174ead802611b475683d1018202d424184d320793c0629985ad0a993b3e7678ff68d371a6c3ec4efb8b2a164c29e855a9dbf02d42ca85c105791d0605f80b500c2487c77e81b9072e05f41b9816724be1d0484d4ead9d5a3b761e8801309a53ab675683dd07ae11b41e880c1016a120c9604ead802624b423683d1018202d424192d48b031c3c173457d8b0218142be4e879226438a4cac913131b4a3c4a8c3d7250924de0c18098925b130425a895e9153170c04b843a90571f44409c70f05c1166e454863a87eb239c8094013817e0fd477d40038026000c2cd47f9878a40da1fac7f907ea20ac2678812912b16ec44a48eb87c2451a409c827102523a647483db07c24382474cfa107a63e7a3fcc3f50ff2192441580c1017e133c285893d25260f6c80d48e787b60f84940485b8b6623523fcc3f5100a133c3fc48058c5a0c7447547f987ea20ac02f87f9100a21c41ed8fbb10b621c41ed80611fee190400b802511ce26341008fe5044a0e5c80648e790e201841ed88e91fed21c681b805f00d23ab48a9480590563b7c94983db20911fe6473805f1d0e018488e88bf00be005c0128865041624dc315898d126a08040f6910c87eb20ac230805f10e2) (ReplayFast.packedGroup 6 0x1fb429987a90dca205c43448278b5201dc03981ef04c61c049b686b70c3a0b842fc85d0904316a445687ed0a661ea4372881710ad20661698312902f07b42a648098cda1ff624b86070c9d1fd624b86070c951fce3d387b90bcd1fc6017801b04011d2e06a874a8f9b074410f47b18fd618d23bac5ed1cde18ea001c0cf00051a3e30a83168007000c34747598b5616d42d98dc88e73368c2e48da68def18bc29e85788ddf1bdc82086ef208d1bde7868f0a8d8313b49c046a18a8a00d2231c1d704910546770822902a10f3e22c8508875b0eb41e78a8703da2a521e7c1e903d62a921d6ca6f150207bc53842f38c0a182c308817f83b20872071c1b911e606da002c0050759034e1eb914c800b001406983d10d42017c37b83d707b6452a002c0d3075a038c1eb83db000a147c0bf8eee800b0eb406980e3000a04c41e886c082ff001407181311236034a071c3ad01c6034c39c82f3124a149c28f846307a640b425583cf129a0f4c06080b5004e005c49f840d204e106c26e817f1f8e14a60ba809a88c7147c06080bf004e008c81f9029095625341e7893f081a40e426e841f1f9605fc0ba815e879f0f3c1e8892d0a5219cc21d839308c51ce639c82f387a2192435082f28d83134c48d801284231bac10846bb9cc6146a353c5250ce51a361bf851b09b71ac439b43ad800a0df6080849e8217181c30a831a81c70014071810b06fa04c4099901886fb042c069805f1f5e0f7489d410b800a038c06983d100be042c7d783db0d423942085c00501c604c406983d120220f4c350901681c7038c02f8faf01a6246c071810b202e3cb480d851f08da260a085c3d1018202d424180e301a6149c29090192036128440c40e381a60f6c1eb83dd250e4a1429380d307ae0f6c784928481a70f4406080b501a6038c08588e71e424a3a10bc37d296a18ea085c0d3000a017c071913502620f447a7929112261484779929281c7034c1e880e31e661a8435340e381a600141e886bb1e7a192426980d3000a1aec79e86490eb204c4417861909661a3401d83b7017e02d429480e30ce60e4c0db8463042e0d4c1a681770f9a10ec3fe8321101218ec40b82e90cb61f442de84db0b324644212906881c7034c00286bb1e7a19243ac8131105e12cc2d480e303661fd430c88191042188432c84ed0fd1038e06980050d763cf43248759026220bc07184b30076040405f80b5036e059c31d87cf0eda042c24e86bd090e20643608621095a064409082e907591d7e156837e8eb3017c475914e8d7704041e886a1093d1a9e95e83e125b11a361cb8e5288c702fc05a8efd036e14a4175c1810ce5085e1a88353016a085a121c621095a1a9c60b42178572046479a8ee302a3089c8db4119802e1d62069c005202604640a8903300be3ecc07183d10486034c489903081a73bf402f8fb3071240840c780611fde0e5c802828d05e2085c069846328b20bac0398fc902ea3e32121c1512066017c7d984cd01c6085c0d98326842f01847f7805f1f6602fc05a8243036e06e481a83970712149c0c89005204240c414680d305e2110c3f9945882a3017c7d981331031046602f8fb3023240cc2518f272069046635d903102a2017c7d99013076e0f44418811b023214a428f9035099a1d7c33982170b8216541e74217888601847f780b50eea085c1468299200a3a0415f42178f6201847f78055004a50b4a3482170d191ec601280770d191dd605a80d31d22401210bc1c905260f4410b855f0b261fe23afc393064d1d0630384988d77054402f8fb30a42149c81a84a3206514162aa82a18c2212720a8d01307a202fc05a89332066134c3248913206206f44388826800b0f4406080b502a2120c00282a1202640441e990168543001415083cfa06e0bce81783d320810a86179815112a505fe7c883d31f15054600282f30a0a02fc02f8055004a05443a083cf076e40947d98fa10a4e05fc0c890310542110c7c68045019a108c99d9005051a02b412882550d1b09247fe43cf87a202fc02f81cf079e3e7c7d881910a4e05fc81482a1099a40bc7c580cd1e3a010c7ec85530b290f3e29383a307a6073c22680c1017e015434686f7032212ac0bf82a11f224cec80486bb29da0f3c2af856b0bb2410a35dc073051a032c35d42a18f624e8413882a08e830014179901320220f4c29390168def017c7d883d31f691a364748fa2839f13d406080bf00be009c011835d09be4e2c25586f71299054600282f30a0a0f44030805f0046005c1af8fef1fd63eac7cc8fed09560f4c7f88ff70a4a19240a886711e9a1a3408989371e360d344518f251fd10546030835f02a1001617983d100c21d043af83e1000a481c912922b0a4e073a0a8c7750ce5001617980050a4e3c24002c1510ebe0f843a0800505e60f4494790e525b21a343f8417f82fe1eaa3f8c6491df51a363248025064e1bd447984d282a31d7c1f0874105e60f44012868d12be05440e481c312fe1fc4921899523b525fe012924723be09bc124495fa1ca43a43f8c6490ee91a363af83e105e60f44350898c82a31d7c1f0874105e60f440a886a125b10546179875f07c21d0428284f507a2030402f80270c923b7c3ba914f24ca0644067822902a21fc42ca855f0d1a16fc224840d0f451dd606080b51db9022e12c808a82a3)))) (q (q (ReplayFast.packedGroup 6 0x1b7e36f8170a33f16dc618512586820cfc0ab81592249466e308861507664d8c20491918b7e156a8c6c67710f53e7e47a83631f3d462e27884ef15c145de2db8c32a2e313dc6fd4c038b6a16dc60151679c46383c8b38c330b6e196430e83f922e145d6373877aa2e7188c68351718b3a1ab49838dfaa2df12dc6fd516789d2383a8b2c6211ed1440e24e85bf0c2615041da910109be03c406184532206057a8aec3b3076a127424b8101096645742d4897f92fe17bc2fc88a6a2bb156c0f1914c90274c743e885fd102538566108e1503de16dc446810122b9457e2f98978a2bb127c2598de51dba18842fe931ca29f013404c514d9d0e18ea8a5cc330b7638b236fc61d0dbe1acc9b685d10bf20b8a0b6c4f102d92536278894ca28f122427050e983de43a289ac1ef03da2c7a892c46311ed448631785450c2d38060f781ed16492bde57b8e0109da2c0257bc4e909e22bda647cc7709d6323a88dc069027d445e231833ea1db184430390eca22b32542748c9ca21b024c21d5103887605e424e510184924d6287fd0ff154613b464750ff89d213c4550497f8c3225fa87cd0f909d213bc6de50f99b8e13ac7014d5da41608a480b4d4fa1f2353c2758d5ca1f313a42778d4c963b07bc58e50f78c42377a53ec4e914f943ce30f86211bed43c638785a4a1db08642c150eb8c321fa24c0c6190ad24db424b849d096604044c08f68a1d315a49b687ed05c9439698d8634a1c707ac59850e1820220da86fcc2503d22e6a866c4ef15f925fe7b485690be625fa863c61f1b9d43160f48b94a18307ac59b50bb90960b9a85ac4f314fd426e84d8dc7214313cc581509b89de13c457150999c3213bc6e65089a11231dc2798aa2a11313bc2788a9ca0c7014424e4e3d8c3a38f282dc65d05a618b430b5057a6da3e4260bcc17049139e62d68e7911ad410e14f837e8ec707b43b14b1583de07b458a4f5d9eba18d281cd34b11ad305e2a08c16a00f1afc80350238dca1cca783c2c51e0d40860f5931ca00f17cc1704ffd84660a1a7fdc03304913fc65ea8c130236278a7ebc0d50131238e30e88e29f9f0b4c47a83630c5a0c7423183129f9707b45934fc7878a12ec7e386349f9319f43e74fc78fae1a242b64fc58a62187c98e4fb9858a189c2b04bbd8b5a16c45de4fb1908e0b9a7d3c6c529ad3e8e39986cd027d3e860f7882b90564c3248fc65d123d3e7e23188189f2b07bc7c8c2c505c124461d989108f971f2c2e84c018b5a30027c6c5b10b5e2ed271ece3d0ba13df635f82e49ef7116c0624f7586920b4c1b183409b9337242dd85b91805372661485bd1b9130062d885af18013dce3108aec9ee307b47274f6b81060a227b4c61d0fd13d9e32e82d31cc13d9632b85330b5a3d8e9a5854c90570b1441548fb8cae14cc2d688fa9ec3114c24b8f5f8922137a512c4bb14493d763e88779260d3d6e22984829eb318ac2c14cb7a9320b8c1628cb69eaf190c1f584d29ea7043c01a4f51a6f618ea7a7c6211e9b188c675463993f218e46244f4989be114c21d4d959e9236542638a549e9313042628a249e8f030c1b74f3d869e392a79cc7a90dca235a79ac4b3092d3cce30c861b194526561ab8994927b001449e4939800a24e2798cefb0ab93cb631089129e4f00bc1274ef181863bc226dc4db06fd32e63bc8cb8866f050419b4f0d8b6624da764cc9d194e31c42d585c90e223c347644f25a706329a791c10105c53c7616282e49e3711e40624f0b804e3c2a78cc6750ce53c56a6f86349e2718846f847e78b5a1f9a787c5ff05c13c3633f87b69e17030426f4f09876a137a755c65b0c3a3aaa77ec77d09cd3bce0ef81d30aad3bc6127803309bd1ec630f87b10e213bbe18a8ee3833a03dc0af4ee181ba120a76fc6b10a353b76415863a9daf16642b487d126da260431b4ed38b0a14f475d486b8b0a21aa765c7a70f721792764c46d0bc93af62c288051d793b1e299808a9d7b086c2be4ebb8c5615e274ad36d05cd3a4e38682e09d23046c9bb4e878b021f42741ce5506fd3a0629980a69cc73a0c80c4e518b5a3592724c01f04011216242863a83b70cdc0ed84a8989b0f142b64c1783a6156a552c635152b18846464a879e1e4c324cac9c5261926360fc855a92ff4db4171495f83c60b9a45fc005117d254e1588e40929b146c724816c9283075c127493f8b6638aa49bcd110c7524ce3118c48925b196c32b8c4c924b4c34624491b8cae32a2489c4b70fd11aae06886aa80030a3c000471781961c5a446c5b3111923ae22a8e92902f0a54a78408b8b66205a021c043011523a678a8f328f0703343c14705852e1c12472c1a1079d1b6607b86d88e2316ac38846ff81921bfa413c07500f23b2476380771d7a538475d952f1da6182c301882682c719740b180312786030c26f819f0081073e05f83b70182073c28684068c73186431c42f38aea0bca451c4e909de2502438c07500ee0cda42bc66d085120be4178fdd045246e2417c225044e401a413c56b0b06264a410c46b0a291fb6080849c84c3237c130899a8d0f07bc13145a582020b9a214c4cb0a5909862d4882104c210a43f688b30b82262a214c5a90cae187447242618cae187403c80770b4a01e40398077262e09842f085970d0e10a2410c8210b7e2522410c98b0b52209c41085c3128e) (q (ReplayFast.packedGroup 6 0x327486f850308fa3b2463d92f308da3b4a86fcc951ea713dc6464c7b98f63244644846b09ee4bca764c5851952325463f83ff1d913b4e9128c6318ca466463349138b7e0dec4898ed326d610e40889237011e125c46c84830c8603047a985549d2b0cac74a8c03195627c486f8c9c93e348e44f884bf190548e626284b713d948ae1a691bb03320d0286fd2251e4b246c74dc619126d3a561a685bf1e4a3a542aa855d0c2614fc9154e9586f619ec7929237092e134c3f981110b7e0d341f5843308763a5486f81790c62156c74d81faa46f16fc1a686110c2a12442ad922ba6c605e47a44f258b7e0cac1a6849f093a134c25984870c2218543f9855b0aaa4d8c1f5814108660fe465591151e4a1f4464a877909cd48a62de8c7aa44b13bc2748c74a43f0d041a1807f242d455e03e807f0685377608d915694a3294425c8ddca43702cc05d81bca4330d3490b80351b0f05648804a23944612fc2638d869447288c25d8a3ca3ef0ab48fb521785b20b6c01a482189de20828fec8a304c13d4e2df853f1ea601ec7a451f58c3a4d228e9c4ef09d228ba8ddc18501aa06f28ccc46b2331467e27b9324a3330ffc65c51778cb2195c67748af8fb622ba8b8c4ef09d233527a4cf490871459e310862319c1305e2758a3092cf1f849ba93108eb711ac27787448657140c19546e7899e162c3fa432b865613562d591768657135460b832b0eb643e43738dbd1bbe11ac52984b91c1e195c8cc46e78c3a0d3437384b3093e04448b384b3092e184424386590fc24dd48b88db51bfa258c4b38a4726224c2c261814126ca36342c58558a2e313dc25c93251471459e6fd84b914d51b9e32c861d0b2e167434886b122ce45c43738db507fe37f433b846b0e2237dc2c2841308fa4b9a373c6590fc24dd42b486e709ee4c1c24484a707fe05047ba8cdd095e28e28b8c6590c3a45c46da8d5b18260ab42358e40a2e3196427b88d4a2cf374c23591708eb7305c195834d0b7e10e43ad916709d219649b584612333187435d475b812601ec1bd85bf069a38444b9875a9e9b12dc2608d8c982f466460b90f91e9932e627b8cb9260d3d368cf86571e9a36d430e8ff188d61aea7a6c65722c9305e2df832b087218cc1bd867b2376466432b861d0ad21f4c7f8863306f619ec2df919f182e3d3487551bb812601ec2df919f09d225cc7a98c170ab633c40f1882aa33f12dc8cdc4c5148d466670784e9237218742b487d314d64c3c6fd5171a2e214528cac5ab233d1d6e7a98ed30ab605e43ad51678966125c24f86110c2a05e49b1855a980716ac601515d8b6e2f428adc4c51475440e259849e9ecf121c2ff91fc89ab388c61285b10cae380c195861d069a3d9c7128de90912135487c8dc70b2e17443f083ff0d221afc9ba84e70e22050470f853d0b0a15640f193631ff70b0c17044d59c4630942d886570b7e0dec9b5843910d63b4c23085d31c3e05e42e484d49ecf0cac7b390f9184a388c32b861d0b6215a43e98de91fe3188431b4f678c66260c4c385bf06f610e433d8093182e3d4c67d855b058a188c7fd48f786c60b4c47b4f538c22150429f8f53093913660f482e089ab3b0426a92eb09ae465226ac4d509b24662769c49f093a190c7234ebd890e125a472c7bb0fa618da284c10112bd0cae1a680810656116447285091303069c9b847f38b7e20b21bdc5bf123d0cae1bd87f31302244c17784090186114c1d983b5093a416c1958c1d18263fc460384f708d6456a4c0c7f306f60d3432e8c35183a13a44c08e9517aa188c60e83f90c6e1f443bc93071825260661a867b0ce616fc8ae84088fe70dec8b386570c3a0fe42d887f312260bbc22d8ed321f23af2489c34d0cba16fc86f86730aaa190c7b08497093e10ec0bc919a8fe7459c1bd87f30b620d3432b861d07f226042e887e10d7e4dd47b393071c2233c431189129ecf3d9c20483b3093a040441b8cea9ecf0d342df90df0ab6078c7c88cea930313a487c8e11220633c23f9c5b10cae18741fc8e95130254cc76987f31d7b165c3f0869126ea1c4470593071bed1fce76985b107f213a46b18e0b055a17243f9871093033a542d8834d0cae187432e83f90cf619cc2df840907663d9c8e985970d2226043888e3286f730948b3837b1d2a0d3432b861d0cba0fe42d891bb0b2e1a4490b8e4b0b7e0bbc204845b00663af48fa52178c3a195c2b487d31c4a33ec90ac6230c6d47f6791849ca377459c1bd834d0cba47f48dd8e4a99db33b42758cd6a3fb459c1bd8e95069a389487c8cfb2207188c2df90df058a156c7fdc1e3288d3a5647a8e951ff6102286fc61122053a562df8c17982e23d21bdcc251ad2437c74a86570c3a16c42e886bf069a3e448fe837b19f547f632b865d0cf619cc2df8409076626047124e95869a19748e98d6921be3a528fdc62d05a644961a69124a3ef1ccc1bf4e9586f647dc0808e9507f21ea438890f91c3e16fc43551f7a3ee4db47c88cfaa3ef479445ac61509391bf674a870086f70b4c2d8834d07f247941bd833f04664c0c37e867f0b4e17f445a437b855a0fe41aa95331da60dec39887a723eb1c4470f51e5855a0d34380873323bf4c0c119833f06aa0dea8e9c67b0ce646ee2df90f8a373196470751b59f2233ba8d6c1e91f2146ae3118f68a34716648d0c73106fd) (ReplayFast.packedGroup 6 0x122429981ef058a1d529d5c1df275213a432c9371275605040ef84e90cb24dc49d6c61b0fc24dd42538dfca757186c1a683411ae61d1e1aa874693ef12bc4fb53a983be384288bc5ad222d4e96310862319bd456e25b915aa73f18645e18f0717a94e763708730a6fb0aac11853718b7616b4618535d83de1fa2407c681101d3ce679c939ea0af16b482b91169e0f188c783535b83de445a756cead26194cf60f59116a637188498e4f0d8c363c328cfc3070466097a88bc63526361c5288ac4af0eda1f3a7bbc1af0189077e7bb81df06563862860c2ab00d208c27bbc1df1eee388a82bc1ef21813f3e16991171031399e1628e669eef415c7e785330cae077c30d8e031eee309282bc1df20ae47ec1aa8d69184a327415691149b0f0d340178d86a22b14cc1bb87310f2a022c5cd5057984a380c29986570c363dde67d8de91eee32727e5c3d309613dde0f782c509121d5631487551f213a5e5bb84eb171537263728e7e8b3b07bc2ce41df83be3f3c1958dc9115e37c47038e2d185a3294680848909ee13a42d8861d0b321dbc2578a62963b07b458e4dc99b92077c7e7867710f616a474b84e91c1e3074678853303de0b147bb4e97915e186c2cc8e970ede383c6fd8d07264229aa7bbc2e10e261a0499e4e978a66186c33b85990b2e15a43b787890d023f2c7bb848909ee415c74b8a0aa0af12e4257851517aa11b40f78cd11cfe104c6824f7798263ddc6754fcb983a33c47bbc1ef20ad3a5e16286290dd9372630d81df1f9e246c6468ca90b5a325488a84890b321dbc9ad42db9cb604ac01782db220116767e58bc283bf0cac0ef859d1c0e37347168df1194a122427b861d26491bf627484b91d2e4c1a2cec32b03be300445786fd0b3a186c7bb8c07186637246094f77855a13a430d91a28b3b0cac0ef8c010c3622bc87c859c8dfb186c6a98d5b1ac637246b8459d9bbe294c6de84b91fe1077e195914b03bd0ebe299808b139d077e1d7832b115e077c0a08df11c0e129c27486ad0b3a187465243af83be186c0a088af1eee1bf41d7919f09d2383c29982ad06fe1cc43ca933d81162e4a8cfc8af17e93dde6098c1d13c63b2625c84e9094e13dc74b4bf58b32216e398875e875f358c6ad84e9233d077e195914b0656077c652861d115e4cf20efc32b273a077c90d83af02020b4c1618615115e1bf446c885a8dfb27e464684b90df90ebe1a683af2375216e45791f509d2358c5fa8c1c8dfb186c86f911510b50ebe0cc937083bf0cac8a581df245604041a6834106aa0cac1d7862d26b90ebe0ef922b069a4d6423193630a0622bc1958e99092a0ebc9d28f7683bf0d341a0910126b2077c37e905b27511bf6195939d0656140c1a6834106aa48ac8808033092a0ebc30d860726fa3b240809359046622bc9d588ef0cda3d2404186fca7570d341a093a983324b7a764c5d31d92437c65493a325f54df61a6910126b2077c231814d26f94e7e29985a2a6fb175c2c14f7785763b2486f904524e647a491a8227165a0ab458743afa4560d3424a810106820d549ac8233115e0cac9cf83af08e210cc21a85a901064df47bb93a58c3a4cf66b68c2d1c0e4cf45d14f778a0627cc64290df274a12e47bb537d915e186c9d286fd8dfa2c9c60e937d17dd4e9645793a4875f0d34880803306824d640128199075d4d766528d6d1a020b149ae46fd83de1bf413153a598c22f0c88a8e76a72f07b49cb53a38b92329a9cfcf6107dd3a6632e8e992201452e2d5914aa73b16b48a550398cae40e29cdc1eb13794e5e7c891b5908e1c525fac1ef055a2fd423693090f721e54387871523692fd67418bf4a71b196432b8c18a7130b149c0c1ef12f325e438a4143828617b29bbc6590cae381299ec4e926793ae62cb85331d714d761bc8e5505c54c8e38786caa3cb1b948f2519fa646129a78dc5390c4e1724105856e9223116c48884de999b11c478d43af89be0ebc047847908692fd66668f9517e93726244919e980330046e44f658c363d929adcc8d13f2312486f84ae9f8f18847e3535585621dd29a8c0fb025525764ae8514a69703740de80c309014d261588be2a2eb45d4983533f87f24e3299ecfa70ba14cee22c82eea6730aac2f3533788a60bba999c2ab0ee91ef615687bc89c74dd4271532f8cb2195c6dd5321891213dc257530f83d22e4a981c46326030c0c19f52fd87fe1c4296fc36f06814b6e15685e68f6f19f43db52d38b92387a5b3c2ad05562d9a968c6571c694b3e16291f4a593071428386f91d114a7629e8558a453195c8d54f8d9f1a48a45df51b9830a035404e4e5f8a7a397a457c65723711fa645786bf05c217e42f987e8a52f4a5c2d785b117fd4a5e6e185bd184139d673a8636a51b186430f85391d5a4e0a92dc5bf003e024c7a45255858a188c17c524b85520dda4c0c0bb130110de03d8081016602f421b4fc78a7217247e3402180fa008490f5247a42e0cfa922c0250189490e03e802b22014906311861f1a0948fe0948310a46f11ac2368c62a33312dc6324ed3992612dc6404e95821e1272489c5390b92168a373c4d3092d0cae74a832b193a244c25984970c223b242c586e70cda1552764cec913d212e46324ec9898612d44f64c7b892e19b4723491386563a5464e90df0a06244c267858b25f1244e1958e951226))) (q (ReplayFast.packedGroup 6 0x4043c7433b866a080c19d8c61154a1f6c36284970c0e44941aa8378867311dc24b849f09220ce4336817d08750cee19a833a867314b40be934708690cd68a5820303be132c19a833913ea22fa19cc1df066a132c3b78202866b452c1018335067222fe2b18c92867314cc2ce880e866b0ce41018335154a1f6c362849d0c0e44941aa837918c10cd610189330c6a1f4c19a8c5f23ee2efa19ac203229633bc0ab81df099624cc31a87d10a661e9c37088bf069a490c1b7833f0466169c19583f9086a020c6308bc3066a2cfa4fac5330c76203c3e881ef0f2a27d23b7caa50fa21e5465485330edd27d65fd88b7180d227663f84eb19290ce610189f5067204048a6856383de30ca19cc53313ea080c31981df0ac6132c8a5880f03de0ce42c6c00511390ce60ef84950222132c70685d30b1a0c9c19c92ae93eb32a410186330ac6077c24a8111099622fc70685d30b1a0c9c9d192ae8f5718cc1908c45191231b44fa8c5f177e24cc31a848902360ab43e791330eea1db47e5478f8b3a22322b1ce0503bd135e11984d6857f181c24b42038ac61eac6558203064e0b4c6c381df035604a40d8913b19420b4c174834d02ce0ca49b1910126b246248e481c108c639940f682bf241a1b54929828d0f1d38161a681ab02e64b7a3d5c2030ac61eaa618d253253e178495449818922125a3d5c98106421eaa4c0c615092d1eae1a681df05b644ec0d592df02e6437480c813114d9158e10181df0cea158c30482d31cd5158e10185630607077c1a6865d1e3217148fd83670cea18b4327830303622604286845d1d3219d430887ab1eb223ba4c0c1df069a14b46508473186122568fd81df069a197478c85c506ce19d4316864f0606490c74c86750c221eac47788bf06562644296845d1eb11eae23b83ee8ac7080c19dcca119dd0ce62e48c2e8407077c1a6865d0672381445a834d03be080c2668d8706820cfc0ab846302520cec0ef84cd1c6a077c266834d04060d04265833f02ae3814a278175093a0c84231865d0c0e184421a89110ac5135e1fc85a686770c9c1884203912a1854101849c867317143d54203912a0b6408882030202077c26682d306420cec16192d126e20ce46558e1123ea30d40f7916909ae472a19cc339130239622b1c5830ac522560ef84cd26e22252702c1df099a040471a81df099a4dc46558e011c0938361a692430cba4862702d1b505cd158e6d48e330b92158a677c1df069a06ac96f48959c6a30d465581ef112932860b9849e993746a48e6859f2389326629985a0912b30d444a8d729923046c89d477d8efa3242649cedd0bfa203a2bdc62f0af531360348fe0988f17246264c31a48649148804c1b8d7e3c3a4c0c34d02ae2602271c4e30fc122568f287148c7318ac33a84d1270d11ee1de8894865711ec23980c483bf18e419581df1c311d5652a84bf1bc1077e31c81df06561d547158c31183613a47024c31896e37b260dc32b0c721d546f6832b03be18e43aa8e2b0c4232849bb914b1ed11d5631c832b0eaa13a470349f7896e27da3aac63906561d542d88c2c8eab1d5432b8639065630663f68df093ef131451f47ed8c323cb23aac32b0c72077c717463983be1d5416182d30c721fb464c8e21184233dc0f782e10d7e1f6c90a47ed8eaa185479a89f70fda14cc32b86390eaa0b4c30d8c19179a30547838489181130660f7882b19f527de3f6863920ad1fb60ef8e250c731d5430a8f350c711df66778fa1183118e63aa86390efa1fb416982c30c2a12740809173114d1fb63be86390eaa18540ef937118624b4470684e90fd91df631c8ca88edf31c445b8c7e8c731dbc3aa82d30586185431c877d183a4d742998657182612249cf477d8a6616b432b877d09d24e94733935b096e337a31cc7550ede14cc32b82d30586186c499863917722edc5d6923909123ab231cc75521be0b4c3b781df13ee18e462449f792663b4c99e8b348efb186c87444e58b421df4272476f8a66195c3aa82d30586186c0ef89f717a6304460d862909ee12243e2876f095e27824fbc1df0c361d5416182d30cae14cc30a89f703de16b424e8101236a0b924fbcc47191618a464984f709121f143b789f68eab326c3aa916503be38841958e1492cf195c2758966a2bf457c2a65165a2ca326c3aa85ad0a664c6c6048621014e2c7a98dd1650a6616b464d875503de4c6c6f446a18a861a828b2c75503be389288ac4bf14b9326e88a89f1193540863119020a22b1d5464c8c9b0eaa415e5dd8c830c42415a64dc75503be326a3aad1650eaa45bc88a535d898a12dc4ec51658eaa445426284b7275a4eac274865913b216b4259861b03de15a49b6837d05cd445688a93ad27561d5419584e90cb24d74607914b22c94d7630d85bb26b944569d693ab0eaa16b42748659275e16b488a53afa2ca304a88ac61b26b93a6624c81731d3118e664689f90c72122488a533d8b5a4cf2810c5330b5a40829d6c755247232a49d590df0b5a13a432c861b11a9203e407854ca7571d54195914b192a4ea67078ddf0a6618840538b92a433398489092189ccf07bc30d8e67090e07bc31182c505c21afc3ed8f350c691fb630d81ef0ad24db43f682e68eab4ea40ef937127561d547ba814109d219649d64755a752077c32c861b1bfa32ac71a8c351a12) (q (ReplayFast.packedGroup 6 0x44fe9e4873e807f034401f50398b5a40e24e2c623138931166228a5c9dfb18bc18d44e589ca0ffc98f85fb1df913962d783ff09d61392178d211227e0bc493f4e758a72172473a4d89933236229d2c2c50c4e082c26c856f273f19f4386522b8b9248ac38852c183d63c027a8c1011ea133be1898317034633bc0944f51a93212cc7a849d583de204a185c9d52581076630b858303b20c2a8edc24506893f7e7ef83dd23b50c2e185821a814301340505389809a00d408780a0918b4db4462536f83da204a900c53d234f16fc2aa4fe588ba3a12767d1a71d9e3f928d3d1a70452089c8e051a7a34e08ac9004fb380ae3eca164c2c905c53ece02c805d1f65491e019802b004a00741a69246a6c707443ea535d8c4213dc9b34e3f809e38fa37dc4890df54d6e2df855c98a7181c6295347819201ba99ec0dd0a594c6e5d08b3d03de2c92620c1e903d6328a472c8e50bd92f3e98d8c4103d22f3a98dc1ed03d62eb2035c03d00d5446611491188613088410e830903b149967a582e4824703ac091470b81e6044a0a7c0eb029d0ad638582b4a4bf114c23f457586020c242ba861680d708ac035416382c604b2922ce9f2931490e01c806c96f302dc061847e96470694a2e429b96f2021459141c5838a094c14d428b80ee0a2c12993a6a47f1774357523b8b82155238dc53d0e35075e0eb821aa473065c8dd4425884a09922e7d53d0bb10bce17993950ab5114622885cea2bf016402d82fca24f0a7c2f64813902617c48af4813902618da783c61d1e0d3a8e30d8ea30be217bc7b15061a24e095c830522b882e1792912d30b092d0f9e1f38634a43313b42cc49378c3213cc49b4ecb9d96168275cc61b1d7147ee2b5929480070a3400151f78b5616d45bd51e5832a01f406e93ea8447015c11151cd83b2087a36bc44d0dad38ee22084a50dad0e3e22383a907910e161c783850ce531b63db856c93074834178927a92e71704416401392c647344b9899f18da004a4b9c96313060c643ec86b118da38ec4b951cd930612e4418420f841e15ba870d0e10935471626288a6a36b11841f751a980c2017c3098605062d462632d82c70ac145a6387865b058e3d9c2b051659fd615ac8094a698a7a018453451338b820a842ad5125812e1efa64cc5ad193143a62e1898c91af16b446b40438196010a79ac5c11e693cce30e8f32801301640044829844e20a201fc3e1007e01b2741ce8329313a8630d8ea0a1bb0adc062508b89d615a2840c0dd28fd1b06360936f293127164e28636a0af0b1c453c107114d37462d585b51ba1411e86e9019026244ea811c24f050d402603d808108713f2e47490468ee337ec71184f71c1d00861a6807d00fe02ec3b88020991f48946474fa18a7e1552000c0cb0001369690b8da49ed3124c9bc4f4d881201026d2cda500693cd62a081f70aad3cb607a81849de73bcc1274f23832a4de222fc50308bd38167028d7282b300d40ac921e9e1f13bc5984e21966a0ffc598425f8472097a1adc2051c420d6a769c3c51bf932e62748cb89d5b196432d8d389d33124424e476183321d840de4e6b80fa01fc9ac4e679cce48ec84582572379399e733825304b24202733d07304aa46ba72cc357189138869db941104aa002a3f1c02f0fc53876204853f0ab5385626f80409c1b1274303861509264c2c0e887a5862e1e9418948178c22156a3b9d01924a608a4906415581ca1dcca74881681ff05540cb80fe9c0b35141ab8d089bf3402492f83d724c936960878159245532863178ca10c2d2a960f481da933b2a947ea899d2339288e7a68a229b1307a41164d8783d212a2677c31701f6185a650c2d5194122fe03088be9913309460e84f718252a966448aa499430b5c01a4c93800a2192233c4ef08ce146a644c22b044a3faa636c98312e613dc4b14c5fa03a495c114921098a718541894c4594a62efe27b8a46954b47e44ce900081e703cc07a861694d31614315857e944f0b5c18949f583320db24eac64925092496234871492432e641058e1c917f017c05f836d062122de3108db4912b001449082b110c91eae3108b888e2b16d47204377864e48fa19ad0f30c6d0c0e16d82030966077c19c8377116a080c259833506ee077c19c83031bf2369425e8a6886ef080c25981df0672452c1bb87150f1d0dde10184b3066a0ddc61a830385a60c0a38ac7ab0a6622da1bbc8bf03be080c2598339066a0ab41bb8da91bfa12f45364377a2960b4c10184b3112a47ec0f7835506ee408c38a48bf8406077c25983391a96356c25e8a1c916f07bc3bed31d0be625e219ac2030966077c19a83390f1e080c19a914b0ef922d66d384bb1bf51df60ef84b306721df23d5cc71097632323c7c78f17e6131c4ec478f897612fc4ea477d8efa1e3c6c484c714851e3e3c784c713da4e244ff478f8a66195c6658c650c46399a3bec4bb097e289c4fd938913d10cd68a5877d1c6a0cd4655477d840612cc0ef877d0c0e182470284988efb077c2598e6c8edf3d2c170420383be06cc1014335986a4e2468442db8366077a101c3350c2a125c101833505b618ec3e8870f05863c8c45a42dba2960cd410181df09960b4c49287d112360d3416d82c30ede24cc30d85330f8a32542448c8c8edf1eac3be437998a60cee29988b6866b0cd424f82030676) (ReplayFast.packedGroup 6 0x108621084170b41200e4018634a90f0d2419f47eba7061fac48954838b3a4abe59f81eb03da2f0a8fdd2af23f6484293cc36b24f1520615d9250a8ff037c2414a299446366c25c8a28933326641184d8b944629146c584c31bcd450625084a322814dc604b85c31e9138ae9b88c2b0b6238aaa3ec1e3095151e62498112a8ef0d4c5865475892e18448c84eb18c3616cc75850398c3640e2a38c6710875446e261911a8ec70ac43b1546f8c463cdaa36c46b0bd93b5e30c8ed69d8b0dfc78a87310be63b12a35c53d269d51a62d58ca8a8cf16b49b74d238b6616d469154658b665072a31c19728b1517e0f6876e838b033c0e2545b831606248a15459a67a06da72cce5918a1348669084f11575515e5d582b11ae5394616381ed12f1155630985549acf39446b35455869e0c9aa29c0950225513e127827ea80716cc51954018c46337214ac299052a47ca9fdc6291a114b6e2db92da85af0b5c9fd425f8b62097a37dc4eb0df50c0e2a383028407151c101433989960ce2000c18b000118062208600a703065ca27435ba7a60d6a921c0c924854d1e01c93468daf128436b4021805a008295cc17d28014ade0b99402a2b7180c305857f0ba505661a68158a0670d3c81149798b5a25e23f4c61d0fd105560c58154a06316c49c046878b761a1a812c5b7266529468ad8a50804300640104be189de2f8279cc5ad1e713d0e1a4921e8a53035429441238312048a347c6070d1d3cbe8128f4307ba3cba812d033204a0f8c1ef9030a04b4adc1f29024a06740cc95c43f587ea4a3aa24c4cd0cea14b2a22c111021e1a82242c4c5090a4e12a21c515267e13829b9c4ef26e5510614f84610bd950de1ab9436a87f077ca1dc5c3123d468e15891a2a7f3046c9fc53fd8b6a4ff2a1cc21903c150de16687c6a86b133407dc12901de03ec24c4e719ce218daa18c53d23214c5e27587f6a5ab170c48a4c91897e3242819d03325a93ec62c28804908f15344238fb0a20b38cc2e48e34a0a70214279931704c9390e8828e4320a550be06d81bca857046c9914fb1858e0b92727cfb11c9d509e7d88e7ea84b07b47d8808aa84713c4545431782fe0c5aa10c2b100c9507e378822ea83b07b4a0c523f808a0efc91f8088a83318742cb85d10d021afca0c541b8b7607bc3ca870f28334c7c2a6541780b2015c09e514983da2c6a18cc4b7063140a61f5847c8acf14c431285668edf0b1c3b75027a052106c813511f906a4522882c0831c86441412c911ea82b035404f54138cf221eaa08c3571a95071619781c488071124201540f80a2013c0c2540d8ad217d42a5540b8aaa14fc7a454078b7216bc716540581e2057aa01c0f1032a057aa00c0d50137013404d5323820e04e49918836a17707b485d53ff96b215629fec46b0bc93ae62d68eb8a7f73dd447a836301ee3a7418d4e83820e3a0a10bc2b1042d4fe631d81390d9e1f6271bc4f31c6d4586034901ca11f118c77e50858062007c0895077984611ac6024f7b810201847bd46fd89ee1bf2090c121211e41dc1299084a17f19b4338839ea08f11dc21d4fafa272436c09890169f3b411c7ce90bf026e3eba7cec13502663e72877c6070c2a0c52825d161209604c487750339e860f8481953f58c5a4fce36c8314a7df0b1445349138b56244a9dcc5c90bc94d3e2e0855aa497170c0ef523d81b202628d8c09308710c4e309860506250486090923d04ae4702090c25904aa46c2035c121277201aa1e6c55f079944861ed806ea05717245d4475388820f4c3a94f2181ba115c7904709892612721c7c24f0e120922092c125269e0e3a3b5c70908c60d1a364c2d521da4482004c009079118061e9876a89931b2430084c883bb07741274f2187d63c82111c0d1044501be068806e9ebf11647af4e55a496395426c4f43a7de3d0c81553ef87a60f5c81e4d419ade35041ab8d04a7d734046b683571a7941565059521143941469868d009d530d2c9f54e439c86095c12990549c87414412a91068e57007404d827e8e0b0324754444f889e1c142b5872a8d1b13c434640119c86002400883c8a7d70d140cf833ea7d334cc67583571ab5145e5968b1516d1136e26d851692cf16bc4b34ff189de3fc29f3c65b0cae245a9b9c46b0a350cce986937306654f9611c808100f601fc03e808520fe419c1ff8145122d25a6083897e928b132c24f494392d22514274894292d313ac2778968a7c718cc19353e1899612629efc07b00fe19b433782869cd70d2473548fb8c3623ea9eec5c3265539de2db8e76a7b70d3c1a488068e2f00e438b53d98b8223ca9e8c5bf20113e261698e6a9f0f01fc03e82d306893e0e7c393d11f06094c7c453d184aa095c7e953cd89e21aea05dc0bd0176142a7fcc07f00fa0d241a14f879f0e3f4412c8ff8a7970b0413f53c79e0a0b929e2c4cf093d0a861509190a787195c2d784f30b314e5e2d69396a1cb439446b53c18cc64dba9decaf909e2380a9ddc8d909223d22560c4ef09e62b024c6c5c113194ede14380d701353e862a081f723213d5e2e08915012e22a48928f610a4a3d247ab8fa0a763195c2d590eaa75f0b2c08282e2a75b13c42cc53ab960e07b45424e9f8c463a7c7c85135966e325c0f58bbaa18b44d48628c1ea63f17f4170527f8b66204a92fc42d01b2497a4eac5bb13a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369625c942a9af304048814d7789da13cc6bb4acb89d62b2a55ccab909e2345a568cad109e613c46bc4ad195a213bc56545738aee15cc6774d8f8172030c0db4d7b8b6a16cc6bd4d8b83d207ac6354ccd858e40c220dcccd1b16106c20b90929b174a0c21190948233046478b841708463e3a666d0972532107c9424b2f9e46061258bcb17165d146627b851898cb31bc4f484bf18c93286a2088a894d33e440f18a6899273d9c7834c47897e35d258bc1ef162d2d66274935c94d3410c47f4a299b2e13a46c7446586a6119206bce5b2471027e06b809e800b00148aa4991800a4d124b6c0051e85258e002944492af00149ff46a1800a1a8249ec00527d924e60028f76926b00146504927800a2d62478c0052711234e00292249193001486e4895800a4202442c00523c921fe0028fe482b300140ac4879800a369243ac0051c190cae002832a90cb0014666483d800a485a418c005243d20be0028e84901b001474647e5800a1f923a5c0051321031600280c4806b001401a4697800a4c2a2eac7a70f3d163696a83028af7170c79e455783da14c41628fb91d2511962e18097050d0fce2d987f686df4b2c95f84dd231d0d6632b8da68573164c2ab42af9452362a111c46504450a8e34b851a844f091404b822707661efa113c005069a056401a833d1e5908260ca8173036d073e002807b244901ae067806a837b08642bd41258c6a39bc41e4119a04e3e2a075c539188d02fe25f93f8816b040479b408da52248342b592a8800b001449e40618b563a6a02fc5af1019004e8f49045044e48d2002c00500250156166820906b20be2012c1011289008e8688f9b044e432a00bc62311c9001600281b30046005c0898944800b0dbc43a94c7004a00141f980551fc24514729900a80ab01541f982291ca6175202ac00507e601848d294c3228a47fa002c83107e60094a6180050baa08a411588c8800b0fcc01294c300c2017c0028fad004f3eac1128fa8800b0fcc05f80250232530c05a81b702fa05cc0b380131062249c0308055000a3fa47f78fbd1f0a232415782a300ea062404686a50da2110443285211da100161f980bf004a0464a6180b5036e05cc013887506de06f411290051f82129400282e904160c942c48956800b03ac0c4900507e600140928f0b105d06f61f980252986249c1588fd2823320c41f9805f11a606f4a618119044a23c20dec137026a089c85b411980be2002012c025004e005c100887506de162c19340278026394c1f98005124e017c013811905623eb4772900482330fcc0138f03124d009e013883107e60dbc0e78023004a04640de8131112a175486c95250faa222419341bd80c2017c88c912c8233009c1f98927056220c409a813706de017c01285d5217a06f43ea402782320fcc493858d055202d415c80bf004a06dc01386f502fa17541248f828bab20c41f980610baa04d48de822723fd1756030805f220e07fe113911082330fcc493858d055202d415c8831000a017c00b802503fe24d40f58fd3220e04d48de4027817e02d40db858d057220c402f8017004a0464013834d0e960934060cf831cce04d4721402782320dbc2c680b5057220c40e780c100be009c00b8025064e29a478c85bf013a103412485d512721e747c14875804a005c43a83f300c202d415c81fb1d9d1d069b484cd0e8121d61b78875037b0c9c0e780bf016a06f444481b690eb0fcc03080b5058225b476748678b924b6a432c0611fea11347f7486180f201d487d457d8b824caa1f9c00510ca004c8d483f309a222121f9c57d000a0fcc43c91a9110a1624432457d90c201842be80c10bad21861f9887890ab170429543f390620fcc2af80c10bb2018402f8e7b10aa218488e856b22c52186252896290ab017c81b813522a50fce8d4888519260fcc1b781cf017e02d4322887510c2215443393dd036d21862d9892710c246d40a148679926219c1f9887510fe16cc30d85c9216a1ee48da85e487e746a400283f310ca162c44243f387e6324a8d4d3e306dd4516030822b044a3fca845c61f211544ee3ca870f263e022a845c5ab0b9239c282cc6592115267e82c914493070b14a3748ff86a6025c2e1828891130d4c2e08f1890a712ac896468f8cae4a321b7c83110a6267c49e80bf016a018402f81bd09961a3c174836f111222fe4c1913a911312fc4b1468f91fe02fc05a805f127a06f426580610d1e125a429c06100be214c34791a920b622fa429c0b50582249c05f806100be0dbc47f88890562214a73dc0611cf523de2d593b8833b08ac7f9415da0b2450a07bc15d01ee396c0ce88f6a567187c3118b4e801f184c304860f0c2a003c2bf52b188da11ac6894f2b9e56390289ad1b30c9246f2282c5bf0a0931ee2c584cf18f6192a210c5c908421792862c60711b120f62da883c8023431489a400da1be3272004c011001a0022835c07300f241aa934c34b067d41fe03b807300f241fa8aad30b0939447e25284a324d1416682c84ab09464ac282cd2b3094a4ad241ac835223e4164211915496db170c8234b25964a0ab45b64f7d833614b22b3c61d03da3df42b350b58cae1e543d3859911ae10743884e758c3e39d2149c4ef216908fe32d8d4483930724149823ea68b01fc9a2548d8946048aa44c0b70186120a2d0c4f71b19) (ReplayFast.packedGroup 6 0x2fc3e887950b5a4dbc3e38e6f067631fa3e3c6230c6a1f4438787c7158d2d8e19d8e6e937b188c31a87d10f2a235c387865719262cfa053c0bf014e265650d8b690c660c946ab88778f8e3312053c6230c6a1f443ca80a716c62702053c0bf0c4618d43e887951e02078c29985ad0f4e1c3c31983251fa6043443b81ed014e1f1c62b48778c4618d43e887950a66195c59691171e0e084e243890c817f06ec3198325042621dc05f859509a64a9a43bc6230c6a1f6c3628eff0c4618d43e8870f0cae272485a89bc817f02fc10986230c6a1086a1087da817f188c10983d1276202fc85b84210406265205fc6230c6a186443b8b85167202fc07f44218c4618d43e887a7068e42dc78742138c4618d43e88795042610845b14cc59cde16548b04b6394363b1c4f344218426188c31a87d10f2a10843878fd30f9e1db46628d572642357a210cd651d8e3162109c6230c6a1f443ca870f1fa61f5c34a87a70f9e27044318b69165a16ac2998f0111ae0d1c0f88b630842084a53bc9c1165a20e453b51198222043c4934c5585424644088810f27a2249a4cac995165504f631186350fb61b141bf86230c6a1f64367811b027a08ac59a437989e23a6a053c5330b5a445c053837918a9445e5b1833b16c13f4e7e98b6917d246b462d4fd39e022c5658a851703d62ec2662c6230c6a1f443d387d3068e3f4a109c5330e32188c32b8619058a3c1c053915f04262d92650cca111fd18f666293830b5617243f587d704661a5431e8280a22b2c2c41c8a6aa22313b42758ae2a20711b45ff50fb88da23da744c5c927f91c4684485988df31c4420c88f6871f0f5c80e43478b5a445c299820d83c6043209dc38f068d02fe08d930d0f9e1c64a1b87d90d9e1f5c34a86890c4614e409d88671cea172447b856f041a3a2437c80bf027a1a7c01d806e8fbf11dc486866f0fbe3d7c2144fd38b5a195c30c90b71fa615a2877c4cb121a25142488101081220dc94d89eb07fe27ba563c4cb121a25142488101081220dc94d8c7307fe320250cc5b12759173650c8c5710722b1a107cc8515d220e451f413b8a72173410740e78c6a1f443ca86190406235c85b80e70275436630c90d9105503fe3e8870f0f9e3e440e3883681f304aca2e80f901fd285e4158a8711e2078c08082a1142d437627689eea1b3071c5434add8b5e2a3256dcadd15b5324e41585491925031601480c4a1a318749e150cd8c3a4622865c62127f52d6625b8b589ceb16ac73a41bd8a8a06f229fc53f234d41ae03a906a9f7313a4a214ecb8c3a45a275ac6571d693ae618e93f499fb186ca064bdd8b563b2a5d7c5bf2815279632b8eb891e3188c9f744e589d61392375c07b11e11af630e8fb8800708a400142dd8cb60b72075c62501d51a6e31d87cf0e3227545ee8bea89af274434d89e4847316cc2d58cfc838f011c38c82c522be195c375410d88ca135c89240e78202195c3e7876d0fa21e9c3ca81670a66235c7808e390a96012c24e84870ac2071c073810d0d7a13fc02c805d0962231a09dc63b0276279411c89d082771f6436787cf0e321f5c34a943702362ebc09d83e126112f764ef820317a2303ca1b8bdc8a970ee429a854aa17b13ac7075031858a40c285bc63b0fa21c3c32b90b58a66324a63ac4ed18e9425600f8f2c9b7736ec570509392863a6a847c09300a5420658384ed1c0d414e56184ed1a71410e9de84e909da2c0a7f2cead1d353a3627687f695e313a42788af0842712341094dc389da1fea6ddc4ed09e636ea65dc6210c46459c26289fe9923462c7f284f31b8527de74680348f8f132c24c8c908eab196c32b8cba8dd7040c109453b93ee1d52245cdcd053313cc58342138e32046c3e382fd03860a6410986eb0a0214ec24585609e1f3c3c59b4e578cda19bc140427384e6395a24cc12b2956124c24c4e478b7e391a56ec4e915b9409e310862319c5403e2e18497093e124424994531e913fd68988135201d20c6028849e82b7044c00240c5869600c400d883102b60312625cca918ae312c5db869b18793a563088e95124d3fc670f84c514cd3fa660384ef184929e67f484f109e6335a149c29316ee13c453c4fe9955a13bc5594fe5a3162bfa6cbc4f3219935f66cb84ef1af93356191814897f313cc2768cd4866716ac2db8bf8847308e41994fd398b213bc62a4fc18cb6195c5ee4957821e04444ab4fbd8cf24c9a7cdc5590c22125a18bd1a70a0a068e30286130c16184418b80ef0252068c7cd4c2f8cae2ea21c5c61f185d0e061c0838a9b7313b42798db8828f051c0204f9b8a8208741894e479c8e125a7c7c4f71c3d3e2e27989689f0b43bc0bf4f83963a2cd21adc2d306c6077c7ba88f51dc6423a0a3c14706b53dde2778c9c9e871a5c49a4f3da80e37321b3c36701893cb604a8f488ed70b4c3b54f238c22258c24c476ba7e61daa5decbbd19513c5e2638d8c9e173c2c8cd8de89e1712dc88a41a7834e0312781c1b501893bbe16983631dde3dd2772c5bd20a53b462da90589d271b6418d4e8d821e00126bbc5b51fe10d961b280c4959735dc5658ace9d0b0c8c9534e7b9b5239be6cf8c710b664dbc5b84d179a2e13bc6894d0b9cb632fc72d94111a15396e68e835719a1394e771831a9c87186c75f4e0d81fa501424e44e789e21fda0b7c16f09cd)) (q (ReplayFast.packedGroup 6 0x8e425d8a2d20b228ea11cca1f20b228820f3c9450672040441b89ef1f1a41644f54047814e012405780470c4618dc3e8870f0cae12cc0f380e98b621fec24f8101106e43744d3404781d202bc02480a70c7a08e419c8047144a28fa023c6230c6e1f4438e80470606135a11cc6230c6e1f4c30c8c01047228cc82c8a4a8473188c31b87d30c32011c4f5905913dd079e4e8804713b903a6057804913a6286c81089c0815f029c02484bf098e02bc31186370fb61b14074875f17e503a60538049097e1314057823901d2188c31b87db0d8a1f443878945020220dc3af8bb681d3188c32b8c091a5a16c40ef87f715ce13b46eb40af814e131426384bf1aaa188c6a38945020218dc3e8870f106e315a024c0af014e03a419d40478c4618dc3e8870f106e3a7c02387cf0e320b148af87a70cae18642d685331c7239e40f380490ff61f149d790d109da0e9c28e8015091e177425d83be8677188c25986190c6e1f4416689a72786403c4f542d193d212ec4f642cf945a12ec50f4213936612ec4d7420f8b561fea074c0e9014e131c25f80af0c4612cc31986370fa21f5c3878689041e084c63288391599084e4a28973020220dc5998f1b190d083e31186370fa21c3c32b820f0b5a127c0808837153e370c64040e98c7a029a057c0a704260b3a024c0470c6e1f443d386570c3214cc71c8e7903ce1f1407483a7015e0122167c6230c6e1f4438784b3067627e2166c6230c6e1f4438784b3067508e61ab89c48427029c26384bf0c4608e431b87d10e1e1f4c25982130b9a0b3c1668d0b13890b364a282cd020220dc46642cf8b9a12cc7ab8021059a131c25f86191b0a3b446ba42cd928a2434088861111a607dc9a74213814e131c25f86330642059c259863d1cf60ce4311869b059e32141668212859f1d6431186370fa21de424c869b190a31cc46388cb0a66084c73c931d0bfe0b44167804b07762434283849119021b5420483ff2622399489b469b8c4618dc3e98619058a084c6d78ed11bb118f631186370fa21c3c2e6c4b313e20cee1be88368473287419d80a7098a131c25f8623047218dc3eb86891a8e25cc78d8d588473188c11c862318b235946b38e808677029c25f8b64847339bc11c82c518ad08e66ab82138c6e1f4432b86190a66084c3e240a7814e341c11c80a70c4618d43e8870f222a32a211cc6230c6a1f443878239014e32a47c881e30b9a20dc08082a106761f6c36287d30c32300c77f83468b9b0cec31186350fa21c3c0538ca90d362e7c8d68c288677029c65486230c6a1f443878f9103c60cec31186350fa21c3c05385cd017e38b22e6c2390c4618d43e8870f0fb61b1453480a70eb21f4c30c834796f641645c842398c4618d43e8870f014e2dac11c8beb235a32a211cc0a70c4618d43e8870f04720d1c654423996d6188c31a87d10e1e35ac65480bf83da3e42053c0a71416029c05f863b0fb61b1477f8b54838f041c11c82e6817f071c05f80a715562d0c5e28c37020e07a48a641c7817e029c0e38b5517aa18ec7d387da838f2d0c61b8bc503d218ec8a687d10fae040438786f31b0e32b40ef8945218232fa05fc0bf038e029c2d5863b0fb61b1431e87d90d9e195c74d88690b9a2ada434ca7309da2d2231eceff165117361bf8107229a08e6115813e817f071c0538c3716862aac08380bf1986170431d914d0b361f440f18cad21a20d2c66094310c79071e0538c490b5608e40e3863b0fae1a543e8870f014e21a42e6935508c222a466e48698472071c0538b5505624d5484584691a0a25cc66845cd968e3d5c5a0947d194108e605382390b9a312405f8d008b9b18ec3eb86950cae2d34299880f03c63c346508b4709d62d220e3c0a7198d02fe29985ad03da203a053c0bf038e029c31186350fa2173431186350fb61f1e3628eff139d173630c89ad2786285c4f3441988da40920e3c0a70c4618d43e8870f017e071c20c85cd13c646b44fc45cd8c4618d43ed86c50ebe26ea20cc5ab0c4618d43ed86c50fae1a243e8870f139e3c6c9aa8a6712e628ac2348a3914d227e20e3c0bf143903fe1558be681cf31fc2348c70817f188c31a87db0d8a02fc77f8b3f0c32188c31a80a7017e4ec43eb86950fa21c3c3e78f91106e078c08082a10832039c0e384eb01fd071e43481c716e503fe5c0886d01fd10663e8870f068f3e440f1833b906e0404899413d9eae077a073c8670f6223dc20c8b18817f029c05f8c610c4618d43e787d10e1e1f5c34480e70b561c6434a82c5235a20dc7c8810103c62514150913317c62f9c5f2811b08d20bf411285ec81cf188c4318b2d106e04044a28b6116ca03ac86c40bf814e188c31a87d10e1e4ec463088371f2204040f182a11a9d029e07380a7017e298c4ca86230c6a1f6c36287d10e1e3bfc54088391671039e07386230c6a1f443ca88d70cae1c3c64989f881cf02fc05386230c6a1f443ca88d70cae16b438780e719263c043ed86c51dfe188c31a87d30c3229c4599856909da04f2073c6230c6a1f443878633064a173443b8a76814f029c07386230c6a1f6c3628eff1745039e2d689bd26de188c31a87d10f2a02fc3878633064a039c19d90ef16c627aa073c0bf0c4618d43e880a70b5a26f49b787a70e3a0ce41a38e6f0406039c625433b937a188c31a8633064a) (q (ReplayFast.packedGroup 6 0x1f443878ccb0fed2b3e3198323008e19e4567834f029221ba567c8a7180622bc5678d20914f011c45385c111e6182c9a748a795ea340c31d87d30c32229c74d89a9118e20ac696c1e919bd2fb64d489a71b0e2fb257acd0312360e9c74d48a78cb217bc2fc8657149e229c57a4d2b8b5616d45704d219a161fec69084bb199134863fd8cd2959f22bc56787fb19a212ec6904acf89e613ac5674d218ff633aa68fcc770982318a26bc7d320b21f4432b93c309ae1662685c9e309762b2a567cacf09762b92573d32f15ce1662579c6f91b2d2b866548ae119b220e451b49c58c324cbc2cc41258c6a1f4c8758acb024a36ec4e28fc713c5049630c84f31da2049457985c915e9340e2da85b7176a2a344eb88f1179133f66ce84691b8d2f9e2da85b717ce2fc2641cc8309824662641cc83097631a2676c35915a23a6a66fcb7f20b22e4a665c8c7106e0e9a603cc071aa6373c4338dd293bf3a7498041e783ce277a663c5930ab109261248387067d33062d5915c95832b046904bed950a13b45c94bd78b6e16d45eb4b8199822cbc0278b80964b2fb459241e183c2185a52bc07f00f602cc9e541e183c21a5a501ca5914ae32845014cc582a23fbc112900497db0ac45f6425da73a0972661d101178a03f2660d40f237109ce0278272997f16d46df4b7596ea3a5a5eec5c907fe11ac5ee4bed85562fb214bc3bb052d32d608080d894df29bc2788b1e995b14cc29c8b9c994348547e48f1a9933326467486251a05326631386291be90de61bc90eb09de2a32649c4c5096e270a5bac4e909de2dd263ac2ad162531662db85b518092bc66f284bf14b11476578851c98af16dc2da8b18989714cc2b04beb8b662faa3dec5b70f792a066fc8a179502285a49fc5ab127d30de7698da8983f37242b4438fa52a0e3c9454bf9853e3daa5f9cf49009a48f404c843301723c2251dc03d2241283e51d8340935b23dc99f87b0935726b425f8a0f09da26aa5edc5b30b6e2f6a5f5c5b7183d2f9e2608bfe97cb44045e2940497c74d640cf9404978b09240cfc33f033e4d625c5cf7d036d2e167ad843897032cbc04e80b726f12dee55d85c90ee10d5e69d8d6906ae33ea55dcabb1c3d2dce9698e2296d74edc1404a45a5fe29125b1cff524f52d862da85b31b952d2633a864e95df16d4a014ae789da13c46db4ad98c363d8a564c4b514052b1e32c865b1a692b16a688e06957b140c55e4abf8b9238a255ecab125492aee70584f71bed2ac67128e1109ee37f2556c4bf098a36b2555c6690fba0102550c59501492a76120947e946728cc6644a9189ba40ea474c8e91f952a061f083db24b929de7cb82251f312736236846916ed271e53b89cd0982271a53bc4c709862e62534d1591cd23eda52dc53d034529166c0846b1b3528ee36c8310946711ac667493192623faa4fdc3f51cf50abe4fd82ae944b125c9e88696944315ec2ca49fb944627ea4f6d20d026a444a289c51313d925ee7f783d51fd924c690383db241506760ce897b1fc208a48de419da3fe06748d2492b9fc2478c1ed91dc913f47a4939822b2089210e49d892b120a227c42193e51261287e7f9922107ae489a50dc26726c128667ee8fe70b3e3f422d0cd930b42367250bd00307a64012474c8e91e511f2625983e307ba1f2411591d092a30ff41ba83d3076d239e951901d07c24a2a1fac3f511ce254480b49fb93f6130c25a8a4493f7296c25e8de693df11f479749ed93da4a1a473c8e707a64042240c0dd090127b680c83d7252127ae9a98ee093d34f4474a49e793b636f42768ae293c736ac2768ad881b3036415049db89d613cc57c49c59b722b7a4dec4ef214103669e885bf1d323d2402780051f42026405c80d909be4daa4d9cdf1097e298a4d7c4c7097628fa4d6cabd09da34aa1d3c3a709e631d24d4c9a909e613ac54849a9951a13b45fe49a7934e13cc2758abe934f347c2768aba934b188487b84ed09d62b6231ec63d1a9a13b45624995955213b464a493594fe13b45c546a19cc21a8449a48d7882e108c85548cd8b6a3362463cbf9155a13ac5584877895232d235ec6bd2265018632b806090d345c467647eb8c6e1f443e9879519f91b561508fa10d7b07e4002469b80fe01ec143420d8a66083478045b18b623a6a31ec4f309d62b222eec3ff052d173627787f6852f38e464c87e7052e4b2228ecdff09da2bea26bc4ef15dd123e3198592877f16bc49b43a7953a13ac550437d89121af219dc2330fd502be1a580ae85b3195c29982d19d7a158211cc657143103a62d58598815f0b6412293591d525012053cefb26b5011e0538047015e282425f8ce6815f011c53580a7008e188c2598633093218dc3e8870f09660c84654883702023e72023c047015e195c4ff8621140216ac0748e8d135103a602380a7015e27fc25d89fb096e280c2d58a010c42195c19c931713f902be05780a7008e131426384bf0cae2abc6658ce1128a040466f84ed0b563b5c61e40af814e12cc02384bf098e13146708657199630f419c849f19a604042d78cdf09d63b5a024c37d1dad011e02480a7015e011c07441e78b6216bc4eb40e98c4618dc3e8870f0cae12cc0748657134a276c276820e808f011c05780490c46029c30c863d0c6e1f443e9870f03ce12cc9c785b105a23a7c0f194750c32) (ReplayFast.packedGroup 6 0x2434308934f0926181c2658945257229fc00b80f702260074126809e85af1e9400d8b6a84274d3c2a0824e81ef3dd416b81ad02bd014e07b80530366288a07bc63307ce014c5118053002e12cc07b878f04260b3c04285bd09e63ab430c849f02021744359817081ef3dd40d680fd092d014e31983e70c6603dc1898053071a005a26bc01b02222cba1c6c3972952090475381af071a3ba462986e6862706cc07b42d59952135c59f41e78c3e0b5486340f783ce14f49a7801703ce03dc6018ead1d3618ec3e8870f17da0e9a0f3c63307ce300c00b83132136079c4ab8fe483cf18cc1898053002e0e4445381e710bd0c4e00b887300a618cc7538241071a036c0d68ee90626331a4abc2d306920d8c47a8463141d21ce1cb805290d3300c7f248439dc60c4216ad46d1c3d0496179831280a7049429e934f00a6005c09281b303be18cc29e82d5276a0ae440ec4d30eab127c08888d285ab300c16a4053824a14f49a7805285ab4f9c8494053802e049407b8ead00a6300c4344053802e049429e80f7276a0ae47568c0300a6040474d83a70b36269a029d4151d5a300c24e849f00a61a5c293884315023a6c4d4887310390ae616a943881ef18bc169836311ea3dd423180f71df90496092835105721704140807f11310ae609286330366077c7568c030c3218ec2c987d10b32250c663861112ae1272092c63307ce300c00b90f30eaa18cc15c8ead0249229e6018ead10d3426c74d485f85a60d8c7ba89df1ca51d561c98c030eaa005c31982d306c63dd44ef86d90636079e3028cc6813f43cc7338ead13521fdc7c6809f17ae415c0f34755a1e63ab44f387f685730d241b18fcf217e181415c438b871643aa1f3c5c11e61084e10984c7097e2b32167c2cf098e311a166cb0915ae2bb45718469078a0f9a00bc047002e18cc166804922ee018430c88690b321fdc3e8924112e6229a330c5c10cba217a024c5c119aa23ca00bc2cd002e018433081df0eaa21a474d84b3009227c24e6c4c71415272e4348598919b13bc72048a7a60a18ea42fc8cd26550b3616686610c46186431b87d116ea47dc61785988e2b16ac42f45cda17a374a166c715059a198400b87150c4618d43e787190b9a170470e88a70afa23369ef8899a69e446489945cd8c4618d43e988990c32300c0ef8fc1119a17345fe84e90fed233660a905917fd229e020835524aa0524a3094a50409217e2da8d248e2b188c3308c7f1eee1c52330c0170366011a26bc5ab18fe2f0c57a8c70813f2b7454b40618b56233200bc01714fe229c030809f09ae1314330934f0a5e280450389fd17ba2822330c8a7002e027c53f917714f2300c92087f6813f188c04f80610966229c31b87d10e1e217c33086230c6e1f4438791ad180626a49c687f690bf188c84487159952246c42f409f80c212cc00b8a7f114e4acc31b87d10fae027c34a89d715121c3c38a8661a69e18448704061802e29fc4538633139a4d3c308860b0c0a47344e58a33053e18ec3e887d70e1e1a545018a79146a19840308cd91a5651b2330c66119ad28d6621908b1951280e31d87d70d2a1f443878a9314062a6c2d58ca128da28d44788ade95372b842da946c9407280c4788afd19422bfa549d089151b018465449cb802e29fc453863b0fa21f5c04f869513ae272c544cb4714e643445a849cb802e29fc453863b0fa2027c3eb869513ae1c3c1498d2b24522a0c47889ca93af2cc46548e89167527364538017139a1c5453f863313ae08845194a7f8b0e4a724e6cc030c3218ec3e8870f14fe27345468ccb17a22a248688bc8951b2eb454d8239195129fe5888b4b14e608e45a849d7853e188c31a87d70d2a1f443878c03139a2d1466585ed08d62a3447889d694670c8c4ce49cd8e1e18644e68ccb18422a4c8688bfe939b2a8c63b89c7a78632a238ac62318060a4c61787f6813f2cdc53f809f16ed135e30c8cd719da33dc26b86368cc32acc8688cf6802f005c2e086331e61135e2d784d686f31f643589372813f43445cb4017914e0de45dd829f0c32005c260835915a2027c6648a330e29027e2608ad106b22f9c3fd4017914e11f44e383791776027c14f80170cc22f3466b8ab3199e07a4234808520e1198631186370fa21c3c8d69297178d005e68f89cd187e31a400b4379914e300c5f289c719ea11f4330837897cb33d44e388a70b6e2f9244cc623113246b267ac8a7168933b630f862319e92f9631d937b19952eee4e388a717ca300c5dd837919da2f1e68184c106b22b443fd8bc69a072a4c5e68bff09e61fec32c8c1499db18cc15581e9064646ca1bcc47d0c761f443878ccb1a0633b42368f6f06f23a6a681ca93179a2fdc5ff84f3235611a47b74bbb88fa18648448b451a3e31a479582ab176613045dd4c6988d248dc6344be5914e11f44e384b30c761f443878be51806332c330cd03096618ec3e8870f199633b42368d210cc20de653c862306f1348625986331d360c8c79d4d03914e3092665c1e9235a29e43f44be589662d167c690891e492bd62349332939b16d463b49c7914e315c1498633064627344e383590ff62d124e6cc5708fa0a4c74d8ced139a3cea567d1c9203208ac92948a7914e12cc5678945121a3e6c08086110c2a124c2c3934f0ab6044c9208c030ce200745f28ead0c6e)))) (q (q (ReplayFast.packedGroup 6 0x18da29ac3eb1151122e3018672856f00540f182b7091614d42d99401263914d62dc8f4f2639122e2f885fd288d0ade00a81e30b6624cc15b4463806639221c8c391193910a62458c48871b1e543878f011a0e3e44654437983fa0052082c105008d0726a7f81c8862b11dc214890d128a3d7c9d08434820b04141bc85450b5a195c8218462820b04141bc85ad0cae19e429a92d5071a16b432b846320a60c5431190f709da2ada1c6c933071914d629a854586f224cc2d68657071b26543fb4379820a15142e18b0b071a504c71185b309e20de21c6d1731a86155c711863709e20e322abc8f30d32051470745458a6a32a229bc9d5186514d6245859d1d3d122e4ea8bd488a307bc7e043bb926a13c453e4347898a146a082c1050532078c93f41058b66041461d86230532078c15bd31d0a6632a214cc299002e0adc6e64329a38a28fa14cc2b7002e0a6400b82b70b6a2c1c65282d705e7041c53142b7820a16cc1798c7e83e3196432b8dda820b276c1a382b70b720ca430c89d510260b5c22881f1077622bc3fb87e10c4219fc57689611bf6377c08285dc862b18dc2998314868f122c1a384f3158614d45858f731cf1122e2dc8c51091613cc5544535877a426c1638acb134a02d44a243478b724dbc75683468917196c10b446385ae35e474d44518c321fac2f885ef1d7d0fa69578ea28733325c52a8afb107233ca1c8c9d518490e3675887d0871716747514387897e23c21bccf4f115e1fda16bced70bde17e479b42b98a8a0ae215fd0c518f5089e2da875a82df13b40b741cf809a073a109c07f044d079e30e8556821316cca2f410385563b9200ac2bf002e084c1bc801516fe519c6e94015a80e00545cd8c9305ad00560f680150a661df200ac1ed1f8a4f047118997133611ac44681e714d618ec4078775020604243eb85f10a6a14dc152869526ce00549fe866508a10de66e693771c3242641bc43838a6616b44074379a80e3062109c1b304250c563e88ecb0f9d084e18a8213057d0d1e3d587f6842716cc9b78b7f185e2a142798ed71d3604044a28212862b06cc00b8dcd280e4ddc2458f130fed0bce9b78b7e857f31fc15f8c9d13f2131416bc3790c750afe0d982be859b1fb464642bf98fe2aa42798017194a0ade2dc891b042f2a543fb41e7a2de2bc2029c2ab04c9005e035946b00d629fc109806b002e18cc0298327180614f431d87d10e1e22bc0f38e9b0ab619a410b86150586127408082e31139085e3178e5f092627d4a77831483cf005c035862f0c66014c193853d0cba0b4c677876b06aa397c248840908c622bc31d87db0d8a1f4c60186191d364a742b9889d042e079c6968c9a83cf300c0f394a1068d085e31d87d31806186466f821717dd09261588c74848703ac65441e79aa241646b0406b80d6014c0f38a571131079e02990f30c6e1f5c34a87d10f4e1f4c6018619115e1fdc2e68c070df23b4470541a385a63a4c1a0419196f23df2035c61900d6064487986370fa2068c45787f7137a09220d1c4b300a6005c31985a90ab6184424d832703450646035805321e618dc3ed86c50486079c4868611115e4d3c3fb81911351079e035824321e60adc0f386571a161fda15bd0f30c6e1f5c34487d10c3222d432b93c30fee2b2c57680eb1611090e2d48243102e2432121c5b50b56079e6d984bb1afd01ae31d87d100d6079c121909b1389090e0298633002e16a4601855b064e296c89941e780d618ec3e887a70fae1a5487985b503ce195c5798e9a83cf324445790ea80d7014c31d87db0d8a01ac486861121e622bc9a78c0321d6079c0c8c75f0c7901ae31d87d70d1201ac6e98db51b9e03ac6c1406b802e43cc31d87d10f4e1f5c34a82e90c3216d403593c3059a48ac584406b8b6a43cc31d87cf0eda1f5c34a86850fa21c3c6548dfb161638c46d382b7078a13cc9d7896908d217dc1f484b104861fa42f6819100d50ade49b8b0a84932b9c56d4213842612fc25d8a2a84273c5c52341e793524e341c541258912433204fc2190635014e029809f0b82198444c802b00f640ca04fc05303663c2c02981b321f2027a07bc6112232127204fcc0303be3f92029c05314fe005c092836301ee0e1c1c1809f0b824d3c2ae82f30c22182c309860503ba0b5a04fc0f7053e005c0928363013e079a07bc017024a0d8c04f821321e603dc4684125813e014c00b8a7f049212cc7cd838d056e0494a548ef8856f0e3414f8053049212cc53f809f002e0e4415f81e70b824d3c15b86110a82126c04d903283cf300c07b87b90fa2079c31b42bf85a63dd44ef82be871b014c1248a7f013e0e343e886370c3e3fc2124c05314fe027c00b909b04920e642e081250ab90e664ab8868849318ec3e8838d07220e64124934f0c1621ba124c09f0c761f441c683912136005ca54886905a63dd4124802f02bd0e360298a7f002e210c1a485bd0719210e04f80f7042717041a78213050103de7568619213603da2deca7f05a60d247ba89df0db20c6c30392b709390afe77182bf063504962e08125269d0f9e47a8f751d3a210a1c6c2d311ea3a7450740f79806166204fc053121a18449a78c030c0e027c4a2810114fe005c07b8ead21e61fdc1d3924513550c4e2d585b5146d027e029890d0c224d3c04f824129523a9c781409f80a6) (q (ReplayFast.packedGroup 6 0x182c7f580c7241a02dc0e68725016602e4056882f23f23fac2cf83b30e0907364f68137050d031e05680b9039902b61ba920701ba482c907846b016e02e43f2907b01b647e41d980b70172037490587e520f63fac01c805701b647e4221859f018e1bfc35494290d3e4d1c15280ad09fa18049024375a41e035483d8feb0072036c8fc80dd2416110c2cf80c70e4a11bc3558765133a50f437f825104aa0dd2392c0dd0e4a482a3aed4f322251c9621192048c1f3fac4ce8a3b2339182e06a907a8767094412c83b28b3f481406e920b0ab70f847f545358e0a103e0218251076709548ce8375a6c247ca19bd16d0db2444a143c73b21a5092e0c28233066d08f63249266846b07f415d91c083933e9c3e041bf8c56192a0b1c5ab1d69049e32e812702c607dc12741638c1e182c301860d0ab5049e30590e90cd608542e081271cba0a1a093c66b0b8240240938163050a1efca19843a82c7085420a8251297208f49d9933500820dd40b1800b046a101ca4281bf074a100c7a2835f0eba167c0e4423d8b8210cc12582150479092ea99814a847b52e411e41278186049c01881991c29049e2e09009042a27c412594b9074210540cc80412766066c0cc840f076e058c0058205024e101c4a883fd27e20cbc3928cbc849719ac2e0824b0509099e2368cb8842b085413388a9224a149c1d9849684cf085404b83530b8222a4239852b27ae385210ac159029a449404b82150cf650fc9ee932d0ec2137c555853f121a14d424b421582b2053489282150a7e05640a684de842b162c77088a882b3056489288a908a606cc9b883b3092e14d477041f98cba3bc49c5415983f2056444c41f9810244920acc5c102b20dc4052879682b3025c29f81f91e6a170413382151de60e140ac4a5b8d8a1acc1bf8bf902e1295e33d93dc94730c9c3094a3590ca22a2029c5b7235a07a4389830700a528ce27b84e911a90fce1b18e9d07e5156e2ad86690c2d283e70282df27d5280e2d585b51afd255e917926f045240f20a8c151033905764ab815c88ab28e42358a5c834f11540d34785803a1e12493c927234d0fce50183f28e5f1cbc98d4a0b82221a5a397c72f188238045e0472f97423104615416182920584505872f22b60edc1ba895107aa3c84200472f941605843058603076e160c4a8837507aa02943978400941700cc10d41618066086c32e803100660d7c505947b049e51cc093800b271604b4197812b02c232ba505c60b0c06052c2c1873885cb18642e890070fed0b4629981ef0c360b94168870c941314f42c2862b273215fa501c34910e5280608386c093bf0aac1058d89235921ce16989df03450c3615581e904be0c346c345d790e6175a4fec61b0c3a31aa495c92b1fbe0f941ec8fda813f1854303809e8baf2da41558be88af312f462643218bae15e217fc2ff064127d663884a91a3927c60fc81f70069279e0ff92668a8b19b421d45178a8a145c62d81e917d127864f090e3176927864ea936f163115ce32e8f890ae5276e0ef93b493af258c24e475b8eb62c5a4e9c9110b05112e80a901b09ba3f0a001d2fb25d248d496e9273208a112c2b5800293a32b146f849c5896e3d724e0c5b3183d26f688682008f9718740f487ca937707ac5a949ab8cf20cc24d4c1e305b9269630e87ca933f3c6c9cf88368ae314c42b8499783c6260e8c8801692d307fc939496185560ac44e941ffa23e44bc250912a82a307fc0a88961044a33142528faa92c33f6c2528fa882a3054411582291ded236e0a685d8905304dc4148135217107fe46d84a5220e07fc7d64957a282267a49bd0d51ffe04c489140ff81fe2c6c1568b6481ff0ac407f4935a99650ba499cb4b02362e0a486c14d1dc1057e5e2815f220123c66c7816491b733148db48d19686046c5b248c98c5a2d2245ac05700ba404a453c46922052276088908e80d74d6c035488d854201aa309c6070c2521ce15882ad164121a64dd82ad1381217e1e280852145210e2a087ed1219206612282b8902f133c9bf480f9e6a00d40fc935a8a8317042a081f70ab51fb6308898d0d2d1fae24083ee8a33196428c47678c5a1d9a3f4c6350fae1a544d645d58baa168a3dbc5391d691eae310861f1bc51e962db8ea526711df616993f306811dae30e8b3887cf0d8c1f3862f1ddd1d9e33a88da8eb707b40f58bb28ac7158c65446f99f062c740f58bb88d334e543d24685970a11f2188c62d1f0a0c422dec5bd137607b44e8467f9532041c4f0466585a60d8c75c8f748cc3421474c42278972089a31ec4d3055e4be2309c6110c2a33ba2fbd0fb0f6e03aa1b3c767092d03161b380c48bbb30dc71945cd9c4a13bc6ea45bd83de4e6a1f4cb1f096e2c6a1c5c38b07d115ce16986a08a8b151c58a44d7a27e2552257c09109ad10a67b28ca887e70d8c40c4391892e51e424f438d8cde46ea16fc047056f04143198547056e0b7c2e1838d067215ca1c6c10503520adc16f85450fa2170c89288a92012114c46488ff03c60e3216fc105056e0c0c08281b30a8a1f3c3b687d10b7a12742438ead1e9e1e5430d83f30a6e14cc78087c505be00342148391191a12bc4fc45bd820a04040d983f28b3b114c770457395423ef21f9c4290c460fca29bc53719510fce756842907220fcc4c1855789d232522a2c63b1976) (ReplayFast.packedGroup 6 0x45a13cc28713f2290c259861f270617243d887d10fae0fe43ca869511ee4ff42308a2d04f209b451f89d903de3c02143c2b523a612cc14386210c6a1f5c34a829513f20ad427484f10cc617942308a4f0fa21c3c26582a5059e0a2c0ef89b8851718d43eb86950fa2284c4d685bf05150b3e1638f670d1e293215ac62114d612cc9d842a58966170c45487e913690a561438a6b0b92299a143c4b30c420a1c2da84ef14d6195c87542878966188431a87d1050e29ac53189f90f2a0eba145c9f90f2a284476389be850f1c3c30c84cb0fe625cc53f8a370626078c32b93ad13f226c40ef84a9141909e62598a2d148616fc3f987e9148106fe2c281be849716cc30d85688407251426581eb80a202aa00cc02b003221340fd41e58c0e18542498698839b36046318d13059e188440141b78a7216bc2ea856c833718946fe4199864e0fd20cacbcf16522c440f78b4c831b520c5d18c2d03d232920acc5bd02b105fe4dd8cfe82f30c3c0bf40f9a9564d4407c412f88d63372091d1a727a203da08bc4ef1d35044e3108b59138a11841fc936a81e301340788179022503d6105803e81db0d4c04b824b08c902a60548d0481cb407c114925880df459480f403d857607f407a8123007a01bc4ea80e5055a0aac596406f81ea048c2d9803d00de07f415d832723660ac44098bb080df204c587403d8a2e00f415680f502460ac458d86f900de12fc2de406f81ea188431d87d30f9e01bc0088517007a0ab41588b0f024616cc79986590912416478689e109da0eb419c8595064e4a2c2a490cd04062c4a037c517007a0ac4156812301ea143c58d83e906321f443e786210a1e0ab4158806f21ca158a037cb0f0a9201bc5378ecb03be2c4a037c5b3071500f601e812301ea061c4ea9148807b04bc1e880f5024616cc31088e51ce2111431b87d11e660aec19385bd24ae3c7c2c7855f2002493492788b5007a15241d183cb0e9253b4351806f03da07ac0f2888f0a02045c24691290f8a1b640769182825f0aec2ca812e830f2ccc0f58bb682470aec2eb812303fa0c9c8d98159200204d409b912929e6435a0acc9dd13e607a44e441238bae0aec091858f025f0c9c92b41238bae048c15d855f064e495c929859507d60f44926924f24a2012c1d187530bb61d22091c5d703fa0aec07240f5857607f4592872f01cb0c9c8d940e3a83210a2068c5ab0b6e308203fc07b00fe3a9c09088b0818f39ac09740ada4664bdc2b592d881134b34859841f25d900fe072803e80fb50fc23e403f893e1d7490280e5241a00fc1f18fea807f481407280e3011202b477a807d241e148c0cd8521241603447f580c7007e41ec222914f242609ec4c88367039d01f695b916d01ca4834044850f00fa128c264948c818f01f4072920d07ca490c35185df0d3a50f406480890a1e11bc21f9209010214d406391f881cb48147f580e5240e01f41eb8a2a81cb132c044403f81c60224287807d01a200fc17a870681c7038c0be907a81c74814071920d0112059c03e8feb0f06149c90540e38eba038c252920681c70224072874d01c6481a072c07d269a048c0b9916c81c738ec36b920b0a42483a068c0ad082a108c04d907a819f1804022842309ad022603e85030111028e55882df13a10226622920e80fb3fac0e6807d24160344056807d2416149c04494890371022603e920b0a4e028c83d8feb007203240568ef502ce038c486848308fa10f42298457082a481c904808907521a943638405242221644ed8159144102ae08980f5092d028e7f5807d2416061c21692090862105405580a302ea45b40be90d301ca059c77a8131026e444c9069381031a140c1c28797241e480c8fc844909ba0a3c0678682830f02ac03e920b08fa028c0be90d31fd604dc90680e380fa482c068c3eb242102ae051817d21a601f49058527050d028e03e920b015a3fac05181b90a4e48344f68137052a434a051cfeb00ae01f490592051dea061c0ca819b0332065c8b6920f2406444c03a813121a61e6495c91f9082a10b4067828f24120e9422483c7080501f6152807d065e0cdc7f5828b015a0a941978337036e034405180ab0cf20dcc77a807d240e0944071827b04f247e44ce82b50c1d0cde90381972226066c90784ab08c23fac49889ed09963632068c32f054a01f40d68feb01a20a2e9d08fd721a6006c09881292225034677a80ad00fa0a9419781ad1fd6034433c8373240e110402e827b01c64674138827905150cbe90380ad054a06e40cb91130336483c255819522da01d40cc9203030e4d4c0dd844100ba01f42308ef51fd624c4068813121a61e848fc85e1051e484ca1685d928520f32152c07d1dea05f48698feb0262444c0cb945d0c2612720c6c18d0a06483a145d1f9133a0a2c8f94295809a4d7a143d20d026e3faa03ec07d2409073690689ed026e53cc869407d8ab641ec2118461039a0a1c3bb807d29850a1e0638feb00ae108c3bb828704a21ecc35785df0e0e143c49a8395073a09443d986a52406031c77a82a5052a09ac33942a5a406033403986d1031e062c19b4287815a0af203ed20300fa01fc0408ff922da47cc21a832f120d07367f5907b23f20a1c3a181cd20f50a1e21186a9081e1bfa0e6c423008a255490340c7888a110c909887f241d02ce211923e815b))) (q (ReplayFast.packedGroup 6 0x6cc6c6818f26fe0a742c2819913f227fc51682a5147d066623e8d8d26fe03e4034841b193a37846d683bd08d240f47da81330332338220dc4c308da40f214ec47d1b1a29046d88de300d211a420e418f8abe063c6c6829d097e106c2c844bf8cee192c30193dd0dde06cc23e441b853a063c33b82150b82106c993429d8366125c30683510cee063c2af86070c9616441988d8d26fe323414e806908fa12fc60488a7083912fe0f484bf04163c148d644bf8c3a334c67082ab062613bc2fc8924883b130c81e42f983d20b9c38986f326f9063e0c78c8d26fe304c4ef8cea85672f2c0048c0a853b27fc4ef89d8845b455c17d418f883a162c1e88c8d26fe33ac6f8800984160b14313853103da022c3c9879b0e3219f435a86bf05f20bf42b78571045a08bc78e818f053a172c159813100111076646937f083a17046758df11bf614c40458e4d1e35107633b864b0c064c9a20dc1cd26fe0e240b042d78b9232a2165c11b078a12f48a894ab21cd093e12783e307be40fa127d2c307ca40b2106ca1f12f60f8c1ee921c839b19dc3fe4199858a0c3a06dc4890b3d03561a7866f0ce219ac99581bb01b6133406a84cb0a4e1d3c6c794710fba51541a781e30696066420d81cd1b19036e24f80d50cde19c4335932b069e06ec06d852128b2083438181eb16f1083633786710cd64cac10140db8cde19ac338932b069e363c0dd852d1efa143206ac66f0ce219ac995834b069e06ec06a824f28e20a6406d84cb099a51dc10681bb099a066206dc24f01aa19bc338866b26560d3c0dd834b17160e4406d801d289d093e06a866f0ce219ac995834f03760d2c29385210722516400e824f299609fa14bce211951085e30d876a841b28ac6378d1b1402364206ac66f0ce219ac995834f1b1e06ec106945501aa1f7c330809509be085a06ac0d500f6026c24f89450806149c4fd4217869e19bc338866b265610cc1b38390841b0d3c33786710cd64cac0dd84cd093e0e4484a92b8830707a460541058966083428b81e30306195c08285ab05ca085a106c9b3030604142d6865709661fdc310849f02020b5c646418394d612fc6fd4105820a060c10684eb0966198c14b84bf1b690a5e51b8533093e04044fc90bb139d04160c184b30bb6041419c8981052e131c9b889f913aa1e3a14bca2b097e36320c1c4b30bb6041414b83390c1618cc9e8851724b6060c24b88d303a2199c33c8a39008d0a5e10684eb09660a5c28b849f03c6040416582e70d7e1f6c45b86368597183c6394297841a13ac6e6420d8bb6041414b83390c3e43dc31b87d10f4e1e5433186330d0608343c789d50a92131c63242978c3e43dc3418e790c6e1f443ca8f010096186425987cf05b214cc3d382cb097e32046d5894b13aa0a5a165c7951e02012c29987a70a9227e440f8a2f052f3b2c165841d052d1a0e6ed84bf149d187e30f8dd9097e292a30fd0f70c6e1f4438784b30a2e078c24f810105ce3204307c4bf13f1041630781050a8e176c25986330c32187c25f8621097618dc3e887cf0f2a1a0c4db82d91e020b0c0f1829915ae125c3068607093e11dc1ba826d16da24440e783ed0d92163a341c4ed097e294a30fc61f09da377a30fc60f153e4f0453d460f8966183c30f8ae515d213ac0f589e28c3f13cc2768dab03d63762307c4b30c42183c14c81e3093e04041d38e870c6d183e0f590808c1726bc6cf46018cc6204a2edd0431446176c2598601097e375c2758aad1302127c9b88101193a077c6048d3b13aa0b1c29d8f370fe61eaa300ca49147a13ac310863714621f444c0849f0e1e4dc408089f903be17d6a4c8d3a8bb718cc2748a508b63410c4578c890b621dc2013c4f715f1008e01188290bb604cc01345e5a25a04c48054023804629dc11582292191177e93788d724c1046641a81350231176e41488008baf2dc415593488bab2d9c58f45bd895234ea2d7c5c3012e26047a4459f897225722b6cf01195115a631593868ac7186c3a841eb81b207aca3a4183930216fc24b849f1e9218340c183308ab7081409382ba8a934b044e740bf8a6202fc0f6884a8a7f0c740a44535a6da1f4c44182e08a47282438d4517a8ea005a27ec4ef2839135ea3a85908993160c2e28941095f086c9cc872a891b13349c8446f96fe13ac5c944678b0a4da2224c605234d11160f181010542005a067c3d3019d110e1a984ae8883130c233419b8c3e066a0a7c189029d10a69e886d48847490464c4317a4020c5a20fc6151985103e2db8958880b13bc75744038a821af212dc4f104b2096c36f43e98696296a0b6c10702d905860b08f4c879b16b410643cb88d623321e3c92119f1017e29c805e8767282c0c243af8b5e3b321d6c8fb1d82105c72143a98b6632fa0b5c3950b7607bc15682650c3a0ea4173816b17e90ea6387885a872b0c1c1c5c7350ebd0e0e98181a286eb11dc18a93a10a890d9e293890c866f2584434432f8a7e203a189c2ab03d2266426c430f8b6607b493242f5a84a17d4a3242cfa002192480642b583da0ac4118913b0de10a961de85b903da3d2c05f42958e1e02fa145cd7f1a262fc41868c6282ff05fc5e94287a2ea4c8213cc1071601045e08b84cf14d9045e2658a5d09660a1c52189f904f2290408b8a2d0fe628fc1c181ed1385045e52185ab0cae) (q (ReplayFast.packedGroup 6 0x1f2405541f1800208ec69f41c5836600020e0c00128ea047e004937f03fa1f8c095811f032b10041ae84a5076d047e0e685bf1ea90476203840109460d72055cfe123ba0f5c8ea406380c60562000c001093e1e140558a2500a251d2055c00100cf127c3c2937f29561c0c02a406383d22f3c7488bfa80ab034c00481cd26fe0e5c10d81508003127c9bf800906a203e433b80ab032a034c08081c50c520b14000805514560d646cf811b09720d746cc857b05a22fea02ac4bd096a29549cb8a5880030714080937f039a19dca1f82fb0eaa0704004835101f202ac0ca80d3049a07f400080551d22056202ad14b058a18a48848fe11e3a016408d811f023a1c4c3868a150d021c6402a806313ba0c345304063a8a221c43b6806300ce18742a582d9108e153c3458a590bf60f5c27d84ac800307f46cf875b0001071633b835101560654069800926fe071412681fd179e00020e2c1c5097a2b220e2ca2b0972333a0cac0d3001219dc9bf82bf0826127c24b8101090e18342bd81fd032a50fc75681f1000209f40e28cfa84fb187431482c51e3a1c4c38686810e32158413e82971e02386c25c8a64852f297c25c8e1284fb0b14314820b0ace14e417e811b14c107c60f481ed179e30a44cf8c26800307349bf816701a60e241cb817d02e6473c0ce91bd20e645ac0eb8001235d065615f84970c1a15ec0fe937f093e52ac33b84130f0a087c0ca41c589722814a138a06832b034c00481cd072e0542069cb3f26fe002433b89cf032a12f45b8841303e20afc10b80d3038a0b145428107106e1c3413e8b9d171e2e9432c8489189509f600489cf032a12f45b882bf0cee104c13e8b8d173e32b4111427d8012273c0ca84bd16e20afc33b8413042e4dfc0f882c50a62088c16c8b90844719641be419581a6273c004867726fe088c0ca834f093e52ac842824d081209f4a158b5484fb2ca414b8ddc849b10049894195893e088c4e78009032a046c13e937f039a00244e794ab01a61e1437a8195023644241cb93a1049909f69918b0e849b417412c912c832b4dfc594810101a619dc00489cf044652ac3c290850dea09340ca82e70e261a045a68f0116a1093608081bf057e51d45b886eb049a2d1c588885f169d093608d82cb05364172111ca8501a700244e780d3097206660d98b9a81a7273c004867726fe06640df82bf01f22dc4069811b169e2d442fb81b31695034e7db80d322a107c63128629169d07169bf8b548333073410b8199139e002433b937f06e60e241cb82ed036607c40e2811b12662d1c5a886571aed071612881671d66450c896828f038a44247db82230e2e4172111c27d05d507161478eb302ce273c39e905d02fa05d417582711f6e43f40e2893683e30bb40b389cf03fa07c48849143225a0a3c39e905d02fa127a0f8c1fd042e046c4998b47032a3b9c6bb419986a207344e780090cee4dfc1b980f9030610049ee8e4b07120e5c0d982db0332046c5948b4d16a22d046668b10833307f40b389cf2212450c8968011051e1cf482e817d02ea10c42178fb7030e43f4534915910c200eca2d8222830f07f486190cf023606520c1c3510cee100419840aba7220cc2004c0091711008e1558bb28013127c0c380090cee18ac32585850e0616240808c8d1b1a4dfc055802300d227fc51f82c5061e0f5c1f191dc8157061c00486770c56192c9bf8c8d0c3a16140c181ed069e28fc5748ce31bb220e432c84ed092e1afc30688910ba1008e7f08fd907aa3f6a004c24d03324dfc0048ce5190e09346f593971be500260048101049a008c9bf8c8d0156334c67185b903cf07b472740ab80123234080824d092e07c424381e7133e37b2004d37f0156093400482ed039a4dfc110818e80130f44004424d857e02aa011c0ab0cee008c2c584490c95008e0118199830e0832011c1cd0332008c1a785c3072e0a22011c1cd072e4dfc176937f039a02ac1e8829d030e0664110819d0012008c0c780c1092e0e241c992b70c2a0d041264023805e1e140958022853b30341598bb6841b1c0c24f4199830e127c0268390831f0e5c0c7400993f227fc5208009147d04ce2a985908157291c6c680ab030e4dfc0348199041a082c9bf82211fe604cc1768faa841b30f40838aae833336340558187039a4dfc0cc829d0f0a087c106820b187a3384261911b0d960e5c387895f033908361068d8c853b01a47d284c319c2082c1108f98833332346c680690156061c9bf8199155e082c16293c703da07a4574829d151d06666c6806926fe066415282f917950a969bf8ce708360b9c38986811e020a9220dd37f03da0a96671829d891a4f620ccc1cd1b1a01a4055820b058a20e49e3871303da1a241c98199272219dc4378f1b1bd906661628d8d00d2082c9e381e9133e303a055cd8d053a127c643818726fe33946d882a51bd60b14520806912b6321c0558497003a1fb40cc429d830e363424f80ab11d2014426b418f804606720c3c187031e0a742c48df6853b063c33b864b0c5637da0c3c18f0cee4dfc6c681870c9618ac6438a4119ca12fc162806903330c4c60641879b1a4dfc0cc81b30836170c2df81fd053a01a420e84c31fc2060c0c38c84830707b40c1441d993a33846f293971bc1106e33b9329092d0a764fc89ff13b228fc8188a428333) (ReplayFast.packedGroup 6 0x41ac1a981311e3209ac84381a1036214844c890a90bc242ba0bdc1310cea4f740bbd33b266e51220aecef1075504c603c807300ee1974413815d1ce604c473e415da916209a0a8c07300ee0544413948f291639ca0a8c11f02a205740bb82bf0b8905de0a8863909a205dc23a80710e9505de78c834d132619d403a807300ee14b47be81b105d605dc8338991048e41bc832856b20d105760a886750629054646f84cd02a23c64130815d0cea01cc03b817b03060cc40df8993030e248c4a3840f1a6e244a0c3c07709d624bc4a7896f078a18942e481b68307262c33a858d129201cc03b86870e021b94275892f08f621b20bdc183115616340bd4183866205ee45084eb11490576459815d12020e540398077081d05461a68151116605740bd8909097a240a0bdc34d0cea0574480817b0c5606fc3258249057621740fe81e9226905ee1a68903121201d40398993078a428c0bd919282bb01d4039807710e2076c39081e9060e103c431415180e601dc40887ff101621c43908307081d047e08f89a10267133400041319e4e07e208fc985134201d408f84e904c204c4099881b094e1e043618871231a202a099c13109d2098403c8133260e2592099c0750f021acc361816d10e219dc0998909123e2112099c67700f20a1c09988e1123e20ea099c6770cca20fc29f9326826300042598079099e232c13388c0823f253c41188cf0cee01d403b811f121e21c40ed871f0e421c8c0f1936d0d221a4ca4c816d0202212409882a112de38e44b54131914609847049326823f233c41186770cba19944768da510924c9ca1f91fc823b16ec4ea8c9d0aae325432c82cc8233435c89481312001034e4fc9499142903362fa8c9c8183025c34288a8816753dc47f40aba9ea0a22014c02b0052008a04cc2e728d1019e01a883d23b5015623190228047486c01a40138ba247d435f82c705ce2d740f48bde801324fc6e882152329001e33f8bc08007432c6fe40018002000c02a81cd00120e5c9bf80f901a608840a840018cee15a4000802308fa07341c480550352140c24f937f06a208b495c8173072e026424b860d264e124400180d308121714835825104fe075c03380131272093c21e80068133008c02a8677092e18342be81df057e00040e6849113de034c145849f17f60aac515847d08124dfc07c8397257204642ef4003892e000c02a86770c0e18343258553264d000e0f180550cee07f42318eb7092e127c3068a0b26c64c9c13d81d304ea0004204907f04a2008c001847d00ce140c79780070f4610fc22392d680cf0004011847d00aa4dfc00480f901a6168462284bd1d22255c2368cfa800700042048002800f015424f937f039a03e406980670132001c81f9231045249c2003c167019a1ecc1c4817301661a940c98007074a1b44936828d2459026683e8f9304524232033d02d244608a4931400384a2008c00083ef0cee15a41e8907f00aa127c080937f039a002407c8167071205cc0d49335112a12040ae8193087a0264001806720be1294852409995760034a1389d080cf3ecc4b480cb051e5394a1e8087008a00e481640558cee1fd402a8099001207349bf863f00ce154405594ab2a4a047407940ab80ce19dc000802326fe02ac06089ef037e026424d935126a6176439c85a1209503069a987ea8157015405582bf041902ae011800113de28aa02ac49f0f0a4dfca558054804f009c58140998a06008e0d98023035a3832011c1b3039a008c004937f093200040698677013234fc08e933d1eaa0e241cb83930156125c30386110c2a192c1a0859108fe115c26440ab893206fc42a80aa813306cc0e6802300124dfc24c800101a619dc1c48397072605847258099037e21bc055c22102a21f8ca9281330e8102669bf8001004607341c481610726392c04c81b30cee125c30386110c9617140da83970b220bdc2c181d7095d026601180010cee0642011c2bf093e06cc0e6839726fe0024176863901a61e14381821f02a100069bf8677039a002417683930002065419840018182073400089f926fe002405582ed072e034c04c811f128a060c01185791871030604c80ab023e0734a3a937f00120bb400089f901a60dd40c18397004630e45d684bd0181008e08d8e910046441a0c1cbcf1d22362c5d940ab801207349bf80ab164600044fc8c9d09720264069840103060e5c1c98e4b195216fc0fe8187031e17940eb893726862f0c22e845904a61e7450c4183801200044fc8c9d097206740c181ea833b000464e937f01562c8c04c8001178602640fe8009000227e425c80c18132073400089f901a64dfc1cb93a1033a075c06040ab8132002400089f9193a12e4055818303fa00240e689f9193a12e40698397001a227a055c009039a00044fc8c9d09720264069937f093e1e1437a83970436067204cc009000227e404c8c9d097215ec00685031ef102662e1834f00124dfc78c806385da0652000c00926fe0bb400081950af5000633b8001062a07140e08001023e4dfc0e6800905da034c05580b908e60e5c0a881d7043600743c2809903e2018c36d892b1456041c54541f183d203044958a2a81570704000811f26fe073400482ed01a607c40ca839707260c140a8820703ae127c080806305ce1c4c379822f015628ac0608bfa8157))))) (q (q (q (ReplayFast.packedGroup 6 0x1920e6c11d17f5071676180d9064e496c43a41c18b7e10ea0dbc2e50bde17e4a234071842201c428041b580e213fa0d8c07103e5068e03886d0834301c4283419d80e24e9a0cad2b11a75064e85f94a90d7105b62c38193032a115c29e816c832b161c1f841938b0e1bda0c3d3f717de0ac459341758b2a05d43178f9f07ea0d9c2894175830618bc7cf81750b0a36a20c1cc710c5e3e7c5b88bfb1a9607a429a873329ad05ee0f68b7082ef16cc30d91a282eb0aec2eb925682db18bc19041318662164207cc23d24d503d67c8887681d702e43a5406b972603ac708806b1b260afc7038c9500ca33c416281ed12f2383a032c0eb1c2201ac6c98065102e358a032cc9501ea382c07c8e070a622e4c04582b100ca1e6a07cc0eb1c2201ac15f8d9281eb03ac708806b1b2603d415f8e0681eb01ac6c980eb1c2218e42c48c9506e6151c5c982b11dfe16cc0f68731046a050c7508461208622a487c40eb992a03d457c80eb020e294a075c0f905ce1afc3ed80ea81f303e49878c1c81eb01ac6c980f51c0e04c487b86370fa21c3c0b78509128904c607c80f51c0e05bc78581e321ee200c0ef8d3881f303d4703806b1b2625dc4b988431c16380c6ef83190fae1a5407c8dbd1d12383a07cc06b1b26377c4bb88431c060c643e886dd0a821fb425b90f7042a125c57c811720ae0e1c0b681751a7233c40a08f751ac503ae87b863680d704c45c980eb1c2218ec3e8879500d6381c64a81ed1e02383a035c0eb1c2204c431d87d10e1e01ac07c81e31f22325207cc06b172603ac70881310c761f443878017192a46b460e821515f220e4529406b81d638441e880f902ee164c0354177992a03e47058cf101d63844098863b0fa21c3c0f184a91a7205dc47a833b1c1d05de5c980eb1c2204c431d87d70de6078c529806902ee08c207cccf1192a2e4c52980690c5e03ac70881310c761f5c37987d10e1e03e40f18231095208bc69c82070562358c1b18349034503e629e80eb13063842075c0f91726294c03480eb02f63ec464a8cf1058a060c2e083131839060e0bd80f901d63ec4291417b9ac603ac07c85851726294c315920126d236f470184410f221b14a6b8c1d0b8221aa07ccb9314a601a470381831c0e2e4c529806907a2000464a81ed01f21334701846d02f62be4821810705e905ee00084cd06a2052480b8fd51c9611f42e181fc81f3294c64a8b93000201a4075862b0c920c7467893691bbe380c6d2811b15f203e47dd40eb972603ac0348a5281d703ac7038b931c160f442c8817b1c0e20140c1cd63056a32520bdccf1192a082c14a81ed283d03ae5c98e0b02f616fc2e08dbd1c1e307423485c9055617ac3dd86e901d6377a0bdc18302f600043248b9314a601a470585d31c1e172480f41839ac62e4c1588a5300d204c40c18e030cea061c23084691b7a156c3398191057609dca384191859e402a0c7c34d1e31061e6b18b930562050c2d58e0e830711b41bf81430e6e198c76f417b9726294c0348e0b0ff2377a0bbc2b11ac505d67018af92086041c4bf8ec50b5218ec2cd914d0fb634e40f1825b07d230720b7c01724b627a44c1413194a612f46ef40f58b664ea2076c3b50b0503a67fb90370ad6413205bd1910b1d026e67480f5170d01e608080ec80ef045c24f40758f0a0144842832703f64f640938409028e06d404d4071933602dc03887a90fa60542038c0b700e201e403b85ab0b4e17c444584210c6d01ce32b80e880e302dc0388637016e18844b24071925201c43e8816f02ea02dc15b898902de1f440ba8ca902624f643e886e30dba01d403c807312fa2f840bb884f02da20ca0bbc215128d05d61a780b7056e1e9c371807900e601dc32b85ab0b4e17c44c581750cf226145f08949042a139c4284175826221ba0b7c0b7056e1f440ba898b0f4e01dc03c85ab0b4e14bc05b89970e1e1b840bb816f112505de039807704c505d605b82b70fa21c3c370807300ee23e44c488ad0b6e32a441b844504c505be7c8888e80e324a43e880710b661e9c71c80b719524dbc44040718fa2262c4cd87a70e3a1c3c05b807100f201dc2d58e750b4e264c2fe88df111621c426c891d1166197416988f5048a05763f68e5e82a3041431d40b7816e21444ba807500f201cc4b2848902dd047e26588d2816f268408f8151016e077c0ba80b702ee01d403b815d116505de05b889700e601dc45c885d055207a412e94d682eb02dc44d890100ea01dc45e81db03d2218a0aec8df154a222a05bc177016e140c03c807302ea42b205bc0b700e605dc03b850302ea420a05bc0b702ba140c0bb807500e641b40bac965130a13dc4ba40b782ee05d489280b7079e05ea05bd24b016e4eec060417b82ee05d41a99125249601d4039807702f6419c8368185212a41a410981872956060c8274187a0b60534784417b82ea22a4442912482ef025c0bac985129201d403c807312ea25945f087ef094d054603a807900ee05441a981311e3205dc138817b02ea45f20bdc35302623c64138867527ba01d403b933b05de4cdc20480c30a5a00c40ba812909a245ec8bc90f500ea01dc92f917f07a63efc40a8135099a46020bbc67502624f740bd8176830712ac4b2417782ee41fa0bdc4cd02f601e403990ab030642b484f84a112c9060e039807902f6) (ReplayFast.packedGroup 6 0x1664569813d1af908ee03185ab1b4105ee02981cd10d605ec5b88d9f031f44ec0c7417b80a607340f1871b02f507265b881c903c6018c02981cd03da367c38d8da283932dc4254870f031f1cc477f4155839a05546388a2b0cee014c6c6818f264e16842818406831f36746688da515ad05566a58c7119a20b146ce8359031e2b5c0e4815511c607c6274806a82ab3674638818f15ae07240aa817b82f6367a0aaccd1058a36740aa8053039a0d6438d85850a7a078c47184ef234e360a0e4c5b30b6a0ccc6cf82151b05063e0c785ab1b4d063e30e8359275a058e398827a82ab368c031cc711b4e16ac0aa8cd100c60d6472286891e362dc20aacda70a720554031855f00a607341ac8c710c3a2dc439c85ab00e6058c2e887b904661afc2f3829f0562352c1a786650502078c4fa415598e22dc4031855f17f618741ac87390f49018e03181cd000201ac0e684e90475018e2af8053039a055403584eb09da13a46c18ad71b3a13341a982150cea3c646c688ef00c505566a58b7117f6369c0e48866820719740c7405398e2014c6a586710cd207c46cf866d10de2fec138810303e2367c2df8d830c3a3e449b68ed100d5040e338866903e2367c336886f17f60ab42df8d831b4e18742d4835919a22dc40f4827502060b4c13f85ff00d613ac98c8967134a055473b41f184f22fec02981f11a9509fe15486710b52395417083550e26467c19f427d8a660eb213cc5c306b2360c5b89465010b13ac03540539b4e09f42df86710cda19a44378b7104f216a41ac8c7119a22fec6c1861d00a60aac1e580851b3a06cc56b427d96e209e46cf8c71272e334213ccb7104f217044fe8d9f039a170c00084b306b209f413f8d7f1aee366213fc1cd0cca34747288c7084fb04cc0e6427996e2073433282759b4e31c468e830d17f508ee2668d9c83b748dc64e41cd9b5218641ac81db047636a40e681db04ea09fc13c8d9f140603ac0a887db0d8a352413dceff16e109d61ac81f782a2158c3e841db83b636a40e681b31a9605443ed942116e1076e56b84ed00d507360e68d9f04ea09f46d4827b042a005c4a181f703b509ee0e68d9f04fa09d456893d104f509d60e68d9f04fa36a40a887d10fa61c3c143828b15a209d406c810104e20b9a145c6630c32077c14a93d1051603dc0ba919128fa34ea14ac01728fa345a145d3d101ee46440f184a91a290a1e13e8c9d09d2319a13ecda904fa09fe30c8359066608ea13ec1cd1b3e36a430c835904f224ec0a887d10b32280c13dcfa103b509e630c807304ef1f440a841cd9b520d640a887d10ac609dc6d481cd02a21f443d387951b3a369c27883cd15ad09de6d481510fa2151c30c83591af643e42cc4275a8462fda138c1e916e109ae2c9812284cf18747ca936d02e9098e15d91b284c305443e8870f177a12a45ed425d8b32197c108c657036e32a207ac7d10e1e1f4c30c82111da203d212dc1510fa218642cc825b125a1144563425b8c3216640db892c844751a4254871482371db438c82c50446046c17e85650961093e13c8c9c849b196427142498cb24862123c3a71056231a11ec619047734440a84235802207e2117c45702c908a62da81b6843f51a44158cc0842718cc74242119f2212a46584027804e2bb2106c70f0cb612a4388420780d6388c70f805f1b8d07e62de8c9c828b051476441f39d3a533a0f8d41b10b5060e27582e4816b0b143118e9f03c6005c05a82a082eb19643bf416d8b6e07a416e40e789220cb200cc0190cba14f431782d30c2e039c7c381c50fd9039e0b680190c5e041407980e70c660c9c0c18175254e149c47340e783e60064073853d1306078c0f881df213507ce0b680190a7a18bc8d380f30c660c9c0ba41f1980606da0bac63302e903ce0798f9e838b07dc40c40eb824e4f6200cc0e70a7a05443e8870f1306078c00c80eb05ce040406c81510fa21c3c0f184a917ae07c2075c0e702a21f44387853d1306078c254801901d64f449f38917120e210408283be81d714f44c181f70032078c07381510fa21c3c3f681f30caa049c0a887d10e1e12a44d3871505c900660b681c506a6085429e898303ee039c0a887d10e1e078c254862f0fae1a5438a80190fda07cc07593d3042a4ae420141f38a7a18bc7fd861681d705443eb86950c660a7c2f6819503660c9ca9e94cb06da03ac7748a2706ed00664828907003211a489341c583e64f440b680e702a21f44387853d1306078c31981f327261f8c7fd925b006a169410c85bf0c5e4e4c7a4808f0a7a127430689d326d643b422b84831f7a07120f9c10501ce05443e8870f0a7a260c0f184a903e63b742f982491e2907ce0a887d10e1e039c29e898303c612a45eb87d303e616943f18b8083e718641a88d0d20b2343a0f8c9a7036d03ce169836306920e0a073c16d0a7a260c0a887d70d2a03cc07381f1057631c46308bc3030e285c98441f1a7a214f44c681f7042a049c21490851e85039e0798c8d18e231fc63080e7167e12ec2da935481e703cc0828a8c81e703cc0d9899481e705443ec86b1193a320c079923721be323c28a41db8fda1b9a079c53d130618bc0ed82150852049c079952483b7320c64e81510fa218641ad81db125a16dc2cc84e9166a106463341db976e044c5dc406582a21f4430c85990cb2)) (q (ReplayFast.packedGroup 6 0xc8c955409f8022027c43d8046813f00447a782df00d619ec08286350fa21c3c3bc80ef0a3a274404f40ef81b219743308f4901d70134078838512d902ce3878779013f14ec1cc936708c210cc1fc84e1228e17fc642832915d1023e6518cff1c2e37bc6d28b0480630b7c31d87d10e1e32dc65240239a8a32ac7178c35199a38d2008c0230062004423b81ba8047004401182bf064e02ca011c09f0062004423b8461007a4f1446c84cf0202043c08884910a060784a798023031a140c0fe808f1fc647a409a910a811f07f401e806b05762744006861b284e0b9c2d98abb0e264db42c48219037a1a540ba8ecf0b8e17542f44011813e00c423b8461102e0314008849f011e077c035810103fa140c0758a6d0e5e2ac47f191e9026a53cc88540eb82a21f44387823501a62d64262811d0b3634ca047c10103fa03ac0c68503011e04148f440eb8a0607c4035865903fa38ac536872f156226948f48c9d0972322a008c817018a027c018847708e21184259811707d603ec0f8806b0cb200441ad85d922963a6c077401183e201ac32c80eb002238ac5f58bbd04c212149d540fb80620fac25980c5102e027c23b846103be0044715818d04c1004603586591e6600442748e9b00d613a432c8ab10e89004628181fd046a004435f87db02a22ac48f640ef8a0607f43978ab1220a47ba062c03101c60314027883107d62eba071d47507d64d6a062c03108f211c49e88365013e07ec3f181d1124e0fac24b810b032e03ea059c7f300620c5c1f5849703ca51d204fc03108ee027c05984cf064e052452b81ba816716bc807409f8b8640241a780b3013e125c3069313018a025c3aa839d01550316059809f201d02ce2e19009006211c423c8f75018a23d4122886502ae1984796815a813f00c4259809f069e170c40b847708c2038c04b844301de2ac44e885b30eea0a7c05940ef812e0d3c2e18503088602cc203879681c700c4259809f102e11dc0f888af01c603ae0758ab081c700c423b850300620fac1a785c3201211e423883650cc23854071931281d73c344e840e387364aaa04fc0310b86402423c847106ca25cc2a084290fda125c1f5898f065e469c2aa80ef0c0a4e5418d4093a70a2c32040cc8b15d6280469840318062170c21d809504da22a43308080811f01ac32c8ab113a216cc01340818722132c9a984de80f712748768004806300c410f807b0fe616fc0e0936b09be030c0758081272a4e8424e860d0c26042c1c08326810316fc9e89191054203dc5f9407b8062087c0bd807b01020fc42c7803d03fa0d6c07193b5113a0ae44fb407b843e06e40bd8435048e064c22f849300f600f41ad80e3011e024c1b28697013e06a409440e3a29601ac32c81f104b61cbc0718e2e848f087c2c783f083274e8424e40319d324e84248801f006200b410f81b90876070421a8669076a102c1f8858f0c5e160c0ec86a10602064c01e421f899e0fba0f0c1fd057631140ac8337237d06e60dc88d9099e18b43068615122210cc33685690ba506e60bd83f1043e091c24e86070c1a184430a891126d610d42c781fd00f615dc1ad93b528e61ed40f080930371091e10f817b0ba61fcc79981fd06b6452c035841507a24e8421a87b50a06116c15e84df074219840b3824702a22ac439791d71fc641d4747923e848f1f443e9870f02ea08d210fc5d30fe600f20f8c3bb15ee43fc9e0851c823b2edc08e8c8483d722744b18f4281d71cec384812881a303ac068828b042618cc19181eb03e2087c1c78052843f300c02381e30aa6504c75681051e9e091c87541f181d618cc191805308fa288c10f41eb8c660c8c02380eb0426014c024847d07e903ae068828b042618cc02380d903d61e1437a80eb09a5009e0358027001a13b417240618c761f44387882b050e45dc53c80610fed034606882130c66014c02381f10092041423e8323043f134c73141f181a2014c0f889f9098e0b520f8c213016a014c145804703c618cc0f88101093e06cc26941f1939a4532068c2130b7e0a2c0f1863300a6011c0688cd51f79034610a81df01a2327474f8cfa81a3034475684c103e23a6a068c21f09820342145c213002e50c4247935a850f17cc31182e11891084e0238287056e18cc6ca859509a6084a143c1b3050e0adc6808b07058a188c1798f36850f0adc59c86330b2a014c319832322c227e213fc62d0c9909ee1fa805284f305f47a44275a0c6234c0fd86430af909c626888c8831f063c158887c8477130c029422989a239b208fcbd9023d07be234805283a716cc03241cd89e608a20e4c1ef284d071628b8f51054105760e2815c82bf074c3f1815e831f07b489d417b86ea25120aac593234d04f61ef8052820717247164063957e389a029c0631b46055402981cd0a460734638815516e204f433a805306b2367c66884cd0002352c3b18e5b0206245456b816b17f505560aa813d0ece07320aac0631b46073418e8b7118e205546cf8d4b02c707b40c74155839a04f43168466827b31c40318da302aa07340b1853f0279058e0b1813d827a352a0b1cd9d039a2dc40b18d9f02aa014c1ac86770cca4c9ca3284f11572394456a4163839a014c435413d827a367c031817b06b2058c5148562827b05ec5b882b10476468403181c91a32367430e8359275a) (q (ReplayFast.packedGroup 6 0x78c0a887d10e1e0b9c08389ce8127008c54240158cba01241a488f51eea0d8c61780cd004601243198093002a47dc0f18a1b013e19e41cf8075035a02ca04fc023193a0a4c172409382a21f4438786330b7e26ac06280d9193a1424798402381022e8c011821502a21f4c30c806b1da22dfa011c02318ae05443e9861919bd008e0248633000e008a047c4a903c6071400b4049808e06640248047167e024c0478007016a0052047c09f051501260238081011e18cc02480cd81022e8a049c093042502d60f180cd016a073453940cd966202d45a3408f993a023c5ca409f83c63a7c5aa408f816a2d2a040c1510fa6023c2dc86190101023e04f81510fa21e54047801503c63c046e940c182024f8204fc08f013e354a051c9d70c2d027e0a887db0d8a3bfc5bf4095818223fa047c2df03a6028c331881303c60254047809f11fe01ac2768b0a811f028c16f86631026078c04f808f1f0e001c06085c305a60d2c32e80d304d20332069c4390876114c7b086a728fd03062e1834b0cba1194122875511521a9c06f80c0812b0b7c0a887d10f4e198c299809f0146204c0f1810d0b86023c48a82d306963e1c003863301a6038c21c809501d6091434b84970a4a134a075c2d311ea067c195867a81c7170c1fc842d1ffa1f9a069c09f0696170c21983f90fce08cc066cbe3068a067c059c0fd0939023e0478ead03ed023e05181510fa21c3c05984a903da1c7404f801100d61f3c27680cd011e05443e880a30e3a1c3c04f801115d9033603584ed0a662a0a059c0a3019a07b404f81510fa202cc75680d316b616b411e40d380d613b453a40cd8146041475686011e1902ce2e1809701663a647a440b3812e0d4c2e181010b02078c81180331e9102bea4c8a74814705443e887950ada078c3d38ca90b5a027c299810d0c3216b4554824900d5027e0a887d10f2a14dca418f008127001c1bc408f8c420492040d05900d5016e120944b217d01065b982068017002c334835103960a04a708289012223fc128820502920d7c02d828d28c20dcc1c48529008204b4177933b289a1cb421e819c80170524005838900820e5c0408053011e4ecc4a8408f872e0d44334865d01560a1479387d5165d02061028007266e0bbc1fe845b0bc2052a005c1e3042a020400583890081002e1e886690cba4cdc177840908b60edc1f8882d0742052c9e793950b160c8c005835f05d2113a040c65d036611f41fe81db032a12a435f87db0712058418e815114890016017800480f318743f0407780d6274437d40559f0e0b4c32e815c809b4a2494184dd230900d679783ef00a500c6248854303b100b60688023803209aa008c4a92932078c03c400d84d6001e0068007099e000446c8607002208a2006c007099e0004008831f000e133c0008011001a008c1b582ed0a06236430382bf0ca216242d781e116c6236c9f483571a82088425c808c8047001c9e28111099e000446c849101d6008443c400d800e133c0008011001a0c7c404400d800e4f142678785039e4eea003c01100d6027c0068023000e186401687f30062108c25986350fa21f4c38780d902020334089817528d22a1c7888cb2805b0044011800705be409c006851d0a7601ac32c80a30c6a43ac3e885a90165001e003802d006316fc0068497093e0e4430888fc805b001c3f98e330022108c035809f001a008c536802d096600c45808cf91bce20e4244811b0e1900c6259800700d6027c006802314da00b457b808109ee1bf41fc936b08c20fac07185150a0a078c8788788800f01ac04f800d004629b40168f330cc22bdc008893f000e170c7a48ab1012602542598390805b32745538c4f028a322a003c93f14da023c016824f000e041c1338ab4805b24fc32c89a5259e05fa014ccab058e3512011c0230cda170c18a4023928a411c02684cb0722003619c801105da027c0358023093e127403b84b30c1a184401487f30b7e048c8c8842306460fac0f1843b1f5e0bac281867b1daa1e5c558800d0232186431a88030bc61f4c0ba8d3a8053027c011849d0926004428180a300520d445978097090e127c259806b1e6600b416f90510fa21f643e987790d6238640ba85a91f7100b6799806b1c5638bc7128659146605d46458d31118a3042011c02d0a06008c015810100220bb404f806b0fe603dc8c884230c620c8c0e881d50292185c24a83ef08c200c45588e33157a44f494984a5013500c631b87d10fb21c3c35880d3019a13a41a3402d8022028c281802302020bb404f8323227a00b42e181fd2396406c0ac872f026a00c2016c03304f100a61b580ae804705f401490090eaa10ec1f58baf022212cc08780350202027c008802306a60152014c111013e00442e180f1005a201c01440f1813e170c2df810100221d5425980238062008a057c325141e49f204fc09f015e492c804943f03be28d40d4867a81d7492c0198f49012e077a057c339013f027c265894502f62db405781ce813f01ac32c8011013e16a42df80eb05be041428e8e9a81d7027c2df85a900d62bdc5588e2f0c36024c25980eb093d024e32c85990f12024c71240eb813e170c33884970f0a107a04fc1bb0022027c5588a6d0cc20bb443d85030cba0c8c89e92ab01e20fac2a280eb1da903c65368ab10a062af409a901a81df) (ReplayFast.packedGroup 6 0x25410a80ab040226f42ce91b0815750ec33b80070b8610dc04b8353048a02ac923953d1019081e32e8353040b170c29588a883cf07242e081e7069e081434d8842840b079c0d9820283cf164c0f341fb93e24d3a0f3c1c90b8204342e98f8111e507260f3858f03920a4408685d31f01079e005811b019a04bc0f881e700310726097800b03e207220fccf1b0199072600c81c9004507960f2814a83ef41245488fcc83e304cc0a581b303cb0064083808083c3002c0f6801883b7027c27b80a681b313a427580d883b30f441e0406d87a201b20eac3d10791014e1e1805283a70f4c02941d187b2014a0e7c3d700a507361ed805283970f7402941c587c2014a0dec3e300a501a6034805283730ee402941b788da014a0d6c3d500a5067e1f28052833b12f40294199878a014a0cac4b500a50256003809482f305e4110417189e205c20c9d3db0459060e540805282ff21cc3be417b89d214620b7c61b1381058627780d080eb001c02985bf0aba141403a838e82bf01ac276808082bb3944020415b877a014a07ac9e50015031e1f681588127024c020800b018e03d20acc6ef00a5031e72880c682ab001c03b41518e1e1c74008400b801638ba014c00b0051026e005809a8297002c53640038016000a009c00b0025051600583c680ff002c03f412f801638ca096c00b0e5d04ae00585dc824f002c2e641258016291208ec00b18b1046e0058b608233002c7154117801608fa089c00b164904460059456821b002c8824105801641da081c00b25a103f6005919481f7002c49f40f580162372078c00b134503be0058c8a81d7002c66d40e38016301206fc00b18f903660058dc481a3002c5cc40cd80162eaa063c00b110d03160058c22816b002c6b940b380163752057c00b1a89029e0058dfc813f002c71240998016349a049c00b1231023e0058b5c8103002c586407780162df2032c00b1821018e0058bc080c3002c59e404980162d4a023c00b1ba101060058e34805b002c181837b1c5d00260058008804f002c6844023801630d200cc00b1955005e19e93be802b040c031400d800e0552005c049001600640358049002e05bc0f18023002a18cc00681510fa21c3c0fc87d30c32088c0ba40158092005c0b781e30016008c00a81df042a04140a887d90d621f5c34a87d10f4e01dc02093fd16f6208200bc017115e008c82181510fa21c3c024802d020a3a6c0f18060802f22bc00581510fb21ac43e887a7008e008c024801511ea005c2e08105005a078ca73806500ee01042da8027104101963308f4880c3020465a8098802f002c023804905a623d41a48f7506c60f9c9818ee3063618140af89828017011c0118049002a18cc0688007002e078c049808f00ca041431883350fa21c3c030800b1ff6031c2a080f70fda185a047c04901a2001c00b809303c6008c00a808f03be041431d80f500c9023e049924100920344003801703c6008c84d8c03011d024e02480d1004618cc4b98587020a024c2d8850301dd024e011804901a2001c00b81050c761f444b98c030c66161c00a861903be1f8c756832302564e6462f836905e2272a032c3350fae1a5464e8ca900ca31e4650812f11ed023e10887f680cb4e8c9fe40478c66008c02380490cf6019404780930166170400b81e302a21f4430c820d04ba245456040938b8218cc33d81510fa21c3c3e98619042a01ac00b81e3123e05d40fc408f811e16ac6b8408f82a21f6c3628eff0029020600b81e3044501960118047009200540c380b309aa05443e88619002e078c12e801703c613540238fe9191e024c047402380920204011806501020124319802d000e03649e880d1003201443f18593124d01960408049024e0192049c1510fa21b843eb8695036e10942f6408f802e078c00c80768103012400b81e300d622bc04080470366444404785b501261fec62440938b6a0b92047ccdd041e374a040c04900d6005c0f1801502a21f443d3801900ee020465492fd194d020603585b5115e060a03bc1510fa21e9c3878dd318fe373c254908b122634a4158823311ea354a032c00701a24f6405940498102012400a8ca5160e298c0328007020a373479e8f8a80cb0204583810700a601a426381510fb21b3c09f40498092020471681b300ca084c68092150fa21de4003808100ee3732032c0810366386403584e91c5a16ac032407780ee37c2024c1510fb61b1404080151dfe35b2016c633014e0a6200ac049002a143c01681df0c322ea45938a85047209da024cba9009203440a887d70d2a00b4066805500a6005487d8ba680932ea400a8619000e041431d87d116fe13bc039402d819a2cfc0a887d10e1e023c5af40238c66001c0164015802a033401181510fa21c3c31980af0202024c02482e7013e078c053c5bf000e029a024c0cd002a01240a887d10e1e02bc0808023012600643eb86890fa618645958b331676196c71b8b31000e090c02940af819a012400c8015004605443e8870f0fa618cc30c888d03c607e44a285930a0a02bc5388b2b1662196c71b40af819a01240a887d10e1e005400c888d03c607e431989450b26141401184a9013e29d2049c0af14e1005602480cd002a024c059c0070c66014c00c8593064e0e3a049c09302a21f4430c809f138e2cc204fc0230532)))) (q (q (ReplayFast.packedGroup 6 0x4a42025c00709a60abc01a806b29124cc40ed809b258e073c82240458082002c0968f64803f029c04f80811b4a009a002c045000a022c0f3801f000e1f0c086804b008a022c00281e7003e001c99b80e6808b174c045800503ce007c003810d00d6076c28192f5015602ca00fc59300ea023a002c10d0ba601940458005003e001c95c8944803f001c0258007003e039c04e80b905dd0016002804500ca022c9c9855300ba034c7de820280bb4e4c0328007009701ac020840903b6140c97583ff01650116011812f0116010429c800500ca001c08e819b008a168c3d487a70dd21ee42b7804b0bce01040978065000e047412c80c31dda476421387b680970104003811d0b461ebc35b90791176424411280cc808b151c1198237008a41e484e90a70096094c02e83a303b2424439f94a904824f240da80e10a1a42c422681d5095604a483040458a8e095c12a91d923c2470c022805d074652a412081d90e7e4f240da80e100fe47ac36b850d23dd01fe00384cb2052142c09491e723de443c25580ce800b0194003811d011604bc02081030ba6043429c8f7f011201fc7cd855923e2132c30880f7093a057c0508eb5000a095c8594089808214e40039393012249dc12082731436103404480df02aa038c07693a511ea03aa048d2cd000e024420692ed0186022420b8e3f25ed030e00381550556038a048c0070172030c9b0924907e238fc49e80892166095407140658b2602442e9810d23e204bc2c980cd25c6066407781e900c902460978593019a03d40cc809101dd03d607a90368123022c2c98075019a02440f881e300460aac17387130de608c407ac069029502462c9808f88fa049409592d880eb048c723807509a5022e2c781c9025e002c298808f0032033404581e10b661e6c35f84a9015e000c048408f801614c409681fd02320064775854d15b21e6c0af86bf006600a4170406180c20b7404740d3800e10240a340b7804603340b680ae812f05a401e402d805a025a04dc1db0a064b7203dcc6d11ed01ce235805f82f601aa02dc1950d7500c6099858900be006c00090290af619dc324862b0b0a07f454e9029291227ac7908ee101ba3b6c993889d287e02f41cf805b006201ec36481ea80bf162400080558c9209ea00dc1490c1a192424b400d9f1e37da001c66500061994006805501f6094402f801911ea3dd40a0815f0cba078c13788f300d6076c04d400d801a007c00d866506c623d4086825100be0104119815f06963e240bf860503f603d2006c66506c623d4086804104663dd40a0834b00d600340f3817f0a06076c30284e50166001c05b863c801b23d4137806b0cca0d8c0868041048a08cc7ba814106961974479817f03b6080430284e5001a02ca001c019000605a430e815f0082040c2d58e450d0201cc47a8233019a034c763862f041a002a039c61d0006057c013807303ca51ac00541e58006057c0819465019901ce02080730f3e07e4097416982d2000c0efc1030016077c37280410a66006404580cc82d3006402085ab0206000c05a815f0c3a39140b4869105a60154097891304661d1c9344169800600640af810303ca05a20efc15f049505a6967802680934b3c0244157a32e4bcc26e92e6828b425c8c3816921b5047e09a9016821f4a1480b81cf251d04160db86ba81a704bc069804081db038c03b80df061a0262069c10d0f6d025e00c809700be07a4066409780be16dc32e80971f7a00ca04dc6590c3a174460d824c812f01ac04d8097017f13ac059409b923e19ec003809b064e09ea04dc34d0cba14aa04bc06b0cb2017c1a68019016a187471e85d1004e0b4c15686c50d6e477a00bc0170065024601380bf0199005e00b802d0006171200bc65d1f7a005a016c66d000600b202fc003004500ce00181de802f000c01e4005820a3b02001c041000a01ac053848900060024005809b0366005c0a0865d0c360d344b380b30b86025c1b8800701a5000e035805f0136001403581410012002c1a68033067e185416182d3000603b402086590c3614cc376877b012103b604b882525a900ce04d81b3000a01ac0ab8141004200240058233008214cc01981450f5a1ab4048d311016500ce2e18097065610ea002c09b0cba0024005861b069a01ac00283430eae0d0411982c3008214cc10281450f521964001805f0dd9001604d80050a3e148401a4005813606cc0108009001602445ec8207000a019c019811f008203b40ad80b281db026c04881b300420d345ec8009040e0014076806b021e0b4c17f8f4705de0132087c00b068a4b7c1198573021a3ce2002c10f000905161d780b281db06ac04d40918c2a026c0d98021069a0d1412283b301221a5a04dc06b0136049c04f804101660ffc004800b0032196405985b900f24dd498380a6813703c4a1f867b012e06a42e181af11522194342405f8912029a004c00900d60854020805f016613ac32b80190c3a174436280b51dfe033202fc06b0366140c0d98041042a017c106809b12e611f409281db01660ffc9728409028a00cc10d80ec828b116c177409b80be08340d9812f021a174c1108323007e4ab404d84f70289083647a805507e5017e0d98041042a0834097810d0166017c3d387b9015623da106c60712e61b9a055c46b013d025600385c3086e) (q (ReplayFast.packedGroup 6 0x8c5cd84f709d200445b784b9030e136a008cc2f17522e2459f861d00462e6c2d58011150a13c40398013000e2dfa008c06b007a2d7c5d485ab185e2e2459f861d00462e6c27484f702ea12242e8932526da1b0c0088b7e807b2ea42d58c2f17122cfc30e8023173600f45bf84050d5a230c035403d80062e2459f861d00462e6c0038095032a06dc9e68a84806300040fe818d030e0aec8de4023915e000c0188639174e01045d1802316fe16e45d4861b008600f2018c0411746008c018404180060afc001802316fe19d401681bf174e07bc5c4862503320102021c02308dd01065d4902b0a7201ea016c4cd0005008e00184cd000619d401681bf174e001c4e785d320562e9c5c4819d004500b659f8ba3005a273a01ed02b04f900b6003803d005a2a14002800116de151c0fe8b272906061c15d8ed902d500b60008003007a13345c4819d080219d45b785470b6616349ee8b5f03fa520c7f0876f038a00b201ec01f0b6606dc5c480338c3a017a018cb7f02b611bc81c8ba8805b00042d98143053e23fc0c3401f800235a464e801f1c3229745cd80690569007e001801f130e03dc0168899042a100c91d8541001633f450583fd04e900b6000800314ba00a40168b9b057601a40c8402d800235a41588b9a803f0004581801f1ad1009e2da8952803f009c014802d020e00c400f8b9a806300a40db84f1020e146c151868d129a1e243c58787051e062c36e870f0d9a05c441c93af05ce0b8c1649499038e505c09f8139019600e41b082590bfa17fc39487272a0e502436981a127aa50f40d8890b03ea06e402983b102a60fec021402d94ba13c40db851b0f8e1e42014c029148e065452e4029833a08ec6f44027804e00a40018001191a329c0cc89f9033a06ec6c784cd0bb20b5c97040298006009400382bf18fe32942798b3f123605da013c0030002009c31c81ba804f000c0008c8d004a27e40ce81bb099a2cfca6182b100d2402a012c00118c1008e0cc92e0803f01a47d18efe801b000c25983eb06150006001801f00021924267800d04f5007e0018001099e003c006c003001a0004267813313d500360d4800c801f007c00792c4803f00a481781d3206d003e96c81cf208100360018025004e20141c48193035e00042678641026601ac281800d001e008c05280a30c2215fc75d81d71ef6521c7b4801e8047003c011849d014605f433486848047000c30894851d75007e0fb836f038a055a006c003026601ac1a88001099e19dc006801f093a1834993847d287e10c47b48184803f01ac001817d0002125432c81af004a0e5c2678641004e04cc259867708fa1a14091943f0b5219a42e181fd061207747678217004500360018001099e009c40281330a06007c00682210ba602b40748029838a073495e40238046048458f4025800600a401280008053000c01380010cee1934303849d06a2122c267813308fa5224215933100d605cc026844b039e4a52013c00306a2000426781330cee19240188149004e04c423e4027800600042678054804b000c267827a804713a4082401f803e40b481f81d32069007e00f81c5039a4aea00fd2c3039e4b5a00ccbbf14b9005e80081bd2499002e00182bf08f9002696b92ef039640fa002c0d5000619d409984cd092e00d498a88f08007052c0058019000605a40578005010202d40888e82800b002c0028009042a02cc07880af010a001400585b5003226a444c400b806601ac07e800b004602fc00b80190c3a196408687bc802f00640058023014e196430e85970d2a001400b84f503b602cc984846103de215c41640178cb201e49ba80410df602ca005c00b0cb2000c003802d02be005c0318e450d2a044c15d85ed08c2060a00bc38b0d2a001400f81e3286204bc43380408017002c00b80ae803f0ab400283070d2a0994984808308c2070200bc15f09d600140118019016631540f184a90e260c1c156825f0081002e05b8018800b077c0358017003e0014013809f0052006408b800b016616e4275802523e9009e00b81170016001405980a70c36052c25c8d76803f000c04b8019000a002c05980af02b6009a002c1df0032001400f8003001605443dc88a908c216cc08885ec8067000c05a40278212033200fc017015d004e0db805a800b00f4001c06b000a000c0d9801903e2020436080ae800b000c0028041003207c432e93d9001614cca1280cc800b008c01380050006007c31780f302be19640f880190c3a03f4009401f803203f40af8659000607c400f40278366000a00fc7cb0091000e053801f00d6076c001809f004e13a40db80db0295007e003806b003e011c02080d903b6045c00c861d0fc202cc9ba83ff228e029a00fc0330006006400f814a800700143178045000603ca022c04b008a170400c85bf008202dc076806109de327469d830d01890116025800500ca001c2e1809303fa4ed402282b9103a057a032c127019a0064005811728c901860b080768097019402581e10199012e032804b023601fc03b80d109de018203fc065001601fc64e815d1a7501fe00c80650096046c03f812705b901fe032804b0236002c08b84fd01310196002882d00ca3cc203ac503254101960f1804b000a20b4092847d0296134c157903d00d601a406c804700c1017680c9287039e) (ReplayFast.packedGroup 6 0x1ac2748c1680170024031849e8013002400b806d0032000e01a8497006a005c007800500064cd406e800b001a0004047810b043a00741c8400d8c1a005c0058003006a0014006809301010036007800b0356022c99a803500aa0034050804a801b00d402a80a500190066043801e8017007c004c50f010a4d0c005806b004e002400c8011005201a400d903c804f143c04e400b8a1e027401a803e800b00e403980050016001c018400b806600bc005803900e6001401380470092018425c846b25e223ac03584f725f1011e008803900e60014158804718fe327425c846b25e2025c93a4047802216cc01c8005031e11841fb4033801616cc03989f9139e11540c7805a805f002c01785b300e600446f48db5191a11ac0c7400b801637c40398dcd1c3232943ac846b0065002e01c8073000a00ec0058158808313ac755400d8146003201cc075001900de038800c806b01440064005808e0032001c00d006e014401a800d006e0144020800300ae01d400293dd1d1602840514005801a00dc02b809d00a200e4051800501410106006803700ae000c028841100ea11f40b2822f16f202f402080910d923c8c04185751416127a025c9e712d207fc4294037806e00fc2938063013900fe1f8800e807b34bca328b56806f019403b8073006e001c04f83f6806f005c036807700e600c604e80c6802f0104006400f801a00d4028800e802b003401a805107e1003600a8063002e007c00a8063002e06dc04e800c802f00b400ac0150062005c02e8089006e013c03d806d044247ec70f8df70972299a01bc03100ba00440298037194e02640254037806200dc00b829f0022013401f8c9d000e00f42358c7e809b00dc01880531c32001c01e846b1b9900fe0f685b31cfe1e6c3ca86c50f7217b477f80a6806f00c4029805d002201cc04d804d0442181c01f805f0416312468081ed0182509a00ac031254e014c02e8011002a026c01b805f9c5234147189397194d00de00b803100ba005404d822101120232018c037002f005c032807900ae01340398030802f004402f804b00de0ac400b925280df01bc02f8ca700960044029809982c638a2037c04f00da0264008405f80de017c110939500da026c02780a1236606340298030814f0124235800700c101be2e98011007e01bc072403d8022003404b847d00ba1f0c053803d00be00fc07280a900df01bc2b589708153373c6538e29009616d40c740a780ba014c027806d0133088462f403d83fa063401e405f9d3a08849ca806d1cae013202ec05700f100c60568015802a01e402b805c802b3d0400a92a526ae1da402f92a918624d5c05d9331034e069404c8221117e02a200ac015006200dc05380970019029e23080a700a60fda053c0111e7e387c2888ca728ca38a201bc09701560032018c0110ee64e5456740158ba64a4404692a9254e02bc00a866d009a01b411040158062004474e92a91e8200dc02686070c1201b40bc87cd24f649a400a91c903da029a057c053033202ba01bc66f00624e5401b40af8b9237ea056c0ad202606f494040ad835a072c80840ab815640640e29286815704f40cf9010814f396401240a3815602b405381cf014502b60d681bd200902ae801925d0396498200dc1b7003d0026004801b206a0744822401b833e073496e40038036000a053c191000500060008282814b000407f40a381f2000a050c001030d027e000934a813b0004486409b9192000a04cc3110005025e000878c812b000410440939112000a048c00128b1023e0009462811750d400140898002173a043d369000500860008020810b00040a640839eb2000a040c8ef000501fe209800280f7194c0014079a682000a03bc64b000501d6322800280e719d400140718c7e000a036c62d00050196315800280c7133c00140618002354a02fc0010581016e0008a1c80b3000462e40578b12000a02ac0010575014e2c5800280a31924001404f8ca2000a026c64f0005012e0008d6e809300046b440478c8e000a022d32b1801010e00081ba8083000418f403b857e000a01cc001298500be0008d5a801b00bc36c91390006043c006928f148e12940214037800207ca017c003021e00344fc89cf005e00e4128834b2546162c01d81ed238e4d941008037009e014480b9097028a032404394d900d900ee0068a62805f043c01d802f04e2000a01dc001001a415493c4039801a0102017c06b001a006403a400d821e000c0008045032e405c36c94f30252436c09b929f09a206ec49a9251251e000c000901721b604dc94f84d1007600e4006838d04fd003600180e1005e405c01c82e900ae16242c5800d043a1fc41d1803f1aba471c14681c300e101160019017227204d4021c4cf253d00e60008043008a425c49a9251008e00e2022c001037605f40c080d71f5d00e601c82ed227100e600081bb0072032408a8faf02e601148c340479aba08ac9cc91c6808b000449a9251031206ec0b3814d00b224cc46882a7055a021c35280b10346053c27c93432541010e00184cd00064a7c464804321b652ac08f9138808704dc80b404180020cdca4040278052007c23e8503000206dc0088f6f1eda4bbc03584f709d2356c0138db48027000c0008013092d00f6000818704c5004e26681ba802301ac4e780011712))) (q (ReplayFast.packedGroup 3 0x18c24f806b0eb20404008802303da34f40208dcc8023006432c8011194a05dc012400d801200ec002807f000e018c24f83ef00d60404008875908c2003400b801989d631fa00bc659002e05bc6524017993e05dc02c400d801a0b7432c8d231349003633184eb05ce1c4c34080a91ee23732005c00900c6125c0068043001604040048007000a01fc01d84870c1a01ac32c8019002e32747a98ca5193a186c646822718fd005e00d80171a75006e2748eab0c3a196401e84f70972235200cc0050b52011200bd49926da0b1c30e8659075241645bb8dad1b82159c6df400d801604040048007007628544fc8aef1d56) (q (ReplayFast.packedGroup 2 0x1f400740018002125a001c0130003000400480050c0e021c03b8063008601f401f40018006005401a8003092e12442498611093e00dc003803b0012197400280dd012a000400e802b00ce171448f870a800300d424f80dd012a125c30a80090016000409d400b801200845054009801a002401d80070016) (ReplayFast.packedGroup 0 0x9000a000c000802d00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37731 : (runProg 6 (evenMask 217) (s37731,get4 s37731 0) p37731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h98 h99 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37731 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3986 u76 76) u90 90),(R (R Z6829 u28 28) u68 68),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4805 u76 76) u109 109),(R Z7586 u52 52),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,Z5262,Z1888,Z1888⟩,⟨(R u57 Z2948 57),(R Z5821 u109 109),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4175 u84 84) u117 117),Z6978,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z4915 u84 84),(R (R (R Z7741 u28 28) u98 98) u99 99),Z1124⟩,⟨(R Z2080 u120 120),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3319,Z6092,Z3319,Z3319⟩⟩,⟨⟨Z440,Z4371,(R Z7186 u52 52),Z440⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨(R Z2427 u63 63),(R (R Z5498 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3530,Z6436,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z692 80),Z4666,Z7339,(R u80 Z692 80)⟩,⟨Z1633,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1633,Z1633⟩,⟨(R Z2664 u99 99),Z5661,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3741,(R Z6712 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4018 u76 76) u109 109),(R (R Z6849 u68 68) u99 99),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4841 u76 76) u109 109),(R Z7608 u98 98),(R (R Z968 u84 84) u87 87)⟩,⟨Z1936,(R Z5294 u117 117),Z1936,Z1936⟩,⟨(R u57 Z3021 57),(R Z5848 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z298,Z4211,(R Z7017 u99 99),Z298⟩,⟨Z1183,(R (R Z4944 u90 90) u109 109),(R Z7760 u28 28),Z1183⟩,⟨Z2194,(R (R Z5404 u90 90) u117 117),Z2194,Z2194⟩,⟨Z3357,Z6184,Z3357,Z3357⟩⟩,⟨⟨Z514,Z4422,(R Z7228 u28 28),Z514⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5067 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u80 Z2489 80),Z5535,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3594,(R Z6496 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4731 u63 63) u127 127),(R Z7494 u99 99),(R u71 Z746 71)⟩,⟨Z1659,(R Z5181 u84 84),Z1659,Z1659⟩,⟨Z2740,(R Z5698 u117 117),Z2740,Z2740⟩,⟨Z3787,(R (R Z6741 u68 68) u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4068,(R (R Z6876 u52 52) u68 68),(R u1 Z40 1)⟩,⟨Z1047,(R (R Z4871 u76 76) u107 107),(R (R Z7660 u98 98) u99 99),Z1047⟩,⟨(R u7 Z1984 7),(R Z5321 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,(R Z5926 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),(R Z4267 u90 90),Z7047,(R u71 Z329 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z4972,(R Z7808 u98 98),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2259,Z5432,Z2259,Z2259⟩,⟨Z3422,(R Z6256 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z4523 u109 109),(R Z7258 u99 99),Z599⟩,⟨Z1496,(R Z5088 u84 84),Z1496,Z1496⟩,⟨(R u121 Z2542 121),(R (R Z5580 u63 63) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z6556 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4755 u76 76) u84 84),(R Z7520 u52 52),Z811⟩,⟨(R Z1736 u42 42),(R Z5206 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2816 126),Z5733,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3832,(R Z6768 u68 68),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4138 u84 84),Z6916,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4890 u76 76) u117 117),(R Z7708 u98 98),(R Z1100 u30 30)⟩,⟨Z2030,(R (R (R Z5351 u63 63) u90 90) u127 127),Z2030,Z2030⟩,⟨(R u62 Z3182 62),(R Z6012 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z387,Z4315,(R (R Z7145 u98 98) u99 99),Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5008 u117 117),(R Z7829 u99 99),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2316,(R Z5474 u107 107),Z2316,Z2316⟩,⟨Z3456,(R Z6376 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4617 u63 63) u107 107) u127 127),Z7291,(R Z649 u109 109)⟩,⟨(R Z1579 u63 63),(R Z5115 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2625,(R (R Z5628 u109 109) u117 117),Z2625,Z2625⟩,⟨Z3675,(R Z6644 u99 99),Z3675,Z3675⟩⟩,⟨⟨Z859,(R Z4782 u76 76),(R Z7551 u99 99),Z859⟩,⟨Z1831,(R (R Z5234 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2888 56),(R Z5796 u107 107),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3873,(R Z6802 u68 68),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3994 u76 76),(R Z6834 u68 68),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4809 u76 76) u117 117),(R Z7591 u28 28),Z922⟩,⟨Z1897,(R Z5278 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R (R (R Z4186 u63 63) u84 84) u127 127),Z6987,Z269⟩,⟨Z1128,Z4922,(R (R Z7745 u28 28) u98 98),Z1128⟩,⟨(R u57 Z2095 57),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z6116,Z3323,Z3323⟩⟩,⟨⟨Z454,(R Z4387 u107 107),Z7211,Z454⟩,⟨Z1376,(R (R Z5050 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5508 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3546,Z6448,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R Z4679 u117 117),(R Z7358 u28 28),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2700,(R (R Z5676 u107 107) u117 117),Z2700,Z2700⟩,⟨Z3759,(R Z6720 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4026 u76 76),(R (R Z6858 u68 68) u98 98),(R u65 Z28 65)⟩,⟨Z976,(R Z4847 u76 76),(R Z7615 u99 99),Z976⟩,⟨Z1948,(R Z5299 u117 117),Z1948,Z1948⟩,⟨(R u57 Z3034 57),(R (R Z5856 u63 63) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4228,Z7022,(R u7 Z311 7)⟩,⟨Z1193,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7765 u28 28),Z1193⟩,⟨Z2206,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z2206,Z2206⟩,⟨Z3375,Z6200,Z3375,Z3375⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4467 u63 63) u127 127),(R Z7238 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,(R (R Z5073 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u80 Z2499 80),(R (R Z5541 u63 63) u127 127),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3609,Z6512,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z787 80),(R Z4736 u76 76),(R Z7502 u28 28),(R u80 Z787 80)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2772,(R (R Z5707 u63 63) u127 127),Z2772,Z2772⟩,⟨Z3805,(R Z6750 u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4091 u109 109),(R (R Z6881 u52 52) u68 68),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z4876 u76 76) u109 109),(R Z7687 u52 52),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R Z5960 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4278 u90 90) u107 107),Z7082,(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z4983 u109 109),(R (R Z7813 u52 52) u98 98),(R u57 Z1244 57)⟩,⟨(R Z2264 u42 42),Z5443,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3430,Z6272,Z3430,Z3430⟩⟩,⟨⟨Z615,(R (R Z4551 u63 63) u127 127),(R Z7266 u98 98),Z615⟩,⟨(R u126 Z1530 126),(R (R Z5094 u84 84) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2570,(R Z5594 u117 117),Z2570,Z2570⟩,⟨Z3644,(R Z6576 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4762 u76 76) u84 84),(R Z7527 u28 28),(R u1 Z823 1)⟩,⟨Z1787,Z5211,Z1787,Z1787⟩,⟨(R u56 Z2826 56),(R Z5739 u117 117),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3839,(R (R Z6772 u68 68) u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z161,(R Z4147 u84 84),(R Z6925 u99 99),Z161⟩,⟨Z1105,(R (R Z4899 u76 76) u117 117),(R Z7715 u99 99),Z1105⟩,⟨(R u56 Z2042 56),(R Z5356 u90 90),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3197 126),(R Z6028 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u107 107),(R (R Z7156 u52 52) u99 99),(R u1 Z396 1)⟩,⟨Z1341,(R Z5023 u107 107),Z7837,Z1341⟩,⟨(R u62 Z2351 62),(R Z5479 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3498,Z6392,Z3498,Z3498⟩⟩,⟨⟨Z657,(R Z4624 u109 109),(R Z7310 u28 28),Z657⟩,⟨(R Z1600 u87 87),(R Z5121 u84 84),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2631,(R (R Z5637 u63 63) u127 127),Z2631,Z2631⟩,⟨Z3696,Z6664,Z3696,Z3696⟩⟩,⟨⟨Z875,(R (R Z4787 u76 76) u90 90),Z7561,Z875⟩,⟨(R Z1843 u52 52),Z5241,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨Z3877,(R Z6807 u68 68),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3999 u76 76),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u1 Z16 1)⟩,⟨Z938,(R Z4820 u76 76),(R (R Z7595 u28 28) u52 52),Z938⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5283 u107 107),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,(R Z4192 u90 90),Z6991,Z290⟩,⟨(R u7 Z1139 7),(R Z4929 u109 109),(R (R Z7750 u28 28) u99 99),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3327,(R Z6132 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z484 106),(R Z4392 u109 109),Z7216,(R u106 Z484 106)⟩,⟨Z1388,(R Z5058 u84 84),Z1388,Z1388⟩,⟨Z2456,(R Z5517 u117 117),Z2456,Z2456⟩,⟨Z3566,(R Z6464 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4706 u63 63) u127 127),(R Z7378 u99 99),(R u7 Z723 7)⟩,⟨Z1643,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1643,Z1643⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5685 u109 109),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,(R Z6726 u68 68),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z6864 u68 68) u99 99),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4852 u76 76),Z7624,(R (R Z996 u28 28) u52 52)⟩,⟨Z1966,(R Z5308 u117 117),Z1966,Z1966⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,Z7035,(R u7 Z317 7)⟩,⟨(R u56 Z1200 56),(R Z4958 u109 109),(R Z7778 u99 99),(R u56 Z1200 56)⟩,⟨Z2213,Z5420,Z2213,Z2213⟩,⟨Z3382,Z6216,Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4484 u109 109),(R Z7248 u28 28),Z548⟩,⟨Z1464,(R (R Z5077 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u57 Z2509 57),(R Z5557 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z6528 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z799 80),(R Z4740 u76 76),(R Z7510 u52 52),(R u80 Z799 80)⟩,⟨Z1680,(R Z5195 u90 90),Z1680,Z1680⟩,⟨(R u62 Z2781 62),(R Z5720 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R (R Z6756 u68 68) u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4119 u63 63) u127 127),Z6903,(R u65 Z69 65)⟩,⟨Z1076,(R (R Z4881 u76 76) u109 109),(R Z7692 u28 28),Z1076⟩,⟨(R u7 Z1997 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u122 122),(R Z5980 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4284 u90 90) u109 109),Z7096,(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),Z4995,(R Z7819 u99 99),(R u57 Z1251 57)⟩,⟨Z2285,(R (R Z5453 u63 63) u127 127),Z2285,Z2285⟩,⟨Z3441,(R Z6288 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z623,(R (R Z4592 u107 107) u109 109),(R Z7274 u99 99),Z623⟩,⟨(R u126 Z1542 126),(R (R Z5098 u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2590,(R Z5604 u117 117),Z2590,Z2590⟩,⟨Z3651,(R Z6596 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4768 u76 76) u90 90),(R (R Z7539 u98 98) u99 99),(R u65 Z840 65)⟩,⟨Z1818,(R Z5218 u117 117),Z1818,Z1818⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5748 u117 117),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3859,(R Z6794 u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,(R Z4162 u84 84),Z6954,Z194⟩,⟨Z1112,(R (R Z4905 u84 84) u90 90),Z7724,Z1112⟩,⟨Z2057,(R (R (R Z5362 u63 63) u90 90) u127 127),Z2057,Z2057⟩,⟨(R u126 Z3208 126),Z6052,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,Z7174,(R u65 Z418 65)⟩,⟨Z1358,(R Z5030 u109 109),(R Z7844 u52 52),Z1358⟩,⟨(R u62 Z2364 62),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3509,Z6404,Z3509,Z3509⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4636 u109 109) u117 117),Z7328,(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2637 u52 52),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3719,Z6680,Z3719,Z3719⟩⟩,⟨⟨Z884,(R (R Z4792 u76 76) u90 90),(R Z7566 u52 52),Z884⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),Z5247,(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨(R u57 Z2939 57),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3903 u84 84),(R Z6813 u68 68),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4014 u76 76) u107 107),(R (R Z6844 u28 28) u68 68),(R u65 Z20 65)⟩,⟨Z958,(R (R Z4829 u76 76) u107 107),(R Z7603 u52 52),Z958⟩,⟨Z1926,(R (R Z5288 u109 109) u117 117),Z1926,Z1926⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5842 u63 63) u127 127),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,Z4200,(R (R Z7009 u98 98) u99 99),Z294⟩,⟨(R u7 Z1146 7),Z4935,(R Z7754 u28 28),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5399 u90 90) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3341,Z6152,Z3341,Z3341⟩⟩,⟨⟨Z500,Z4416,Z7223,Z500⟩,⟨Z1392,(R Z5062 u84 84),Z1392,Z1392⟩,⟨(R (R Z2478 u16 16) u64 64),Z5527,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3572,Z6484,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7396,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1650,(R Z5176 u84 84),Z1650,Z1650⟩,⟨Z2723,(R Z5689 u117 117),Z2723,Z2723⟩,⟨Z3780,(R Z6735 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4060 u90 90),(R Z6869 u68 68),(R u1 Z36 1)⟩,⟨Z1032,(R (R (R Z4858 u63 63) u76 76) u127 127),Z7638,Z1032⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5315 u90 90),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z5902,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4259 u90 90),Z7040,(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4967,(R (R Z7799 u98 98) u99 99),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2249,Z5426,Z2249,Z2249⟩,⟨Z3388,Z6240,Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4498 u117 117),(R Z7252 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1484,(R (R Z5082 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u57 Z2518 57),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z6548 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4750 u63 63) u76 76) u127 127),Z7516,(R u80 (R Z806 u76 76) 80)⟩,⟨Z1715,(R (R Z5200 u90 90) u109 109),Z1715,Z1715⟩,⟨(R u62 Z2789 62),(R Z5727 u109 109),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3827,(R Z6761 u68 68),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4128 u84 84) u90 90),Z6911,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z4885 u76 76) u117 117),(R Z7696 u28 28),Z1088⟩,⟨(R u71 Z2018 71),(R Z5345 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5996 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4296 u90 90),Z7124,(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5003 u107 107),(R (R Z7825 u52 52) u99 99),(R u121 Z1279 121)⟩,⟨Z2304,(R Z5460 u117 117),Z2304,Z2304⟩,⟨Z3447,Z6359,Z3447,Z3447⟩⟩,⟨⟨Z631,(R Z4603 u107 107),Z7283,Z631⟩,⟨Z1564,(R (R Z5107 u84 84) u109 109),Z1564,Z1564⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5620 u107 107),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3663,(R Z6620 u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4775 u76 76) u107 107),(R Z7545 u98 98),(R u65 Z851 65)⟩,⟨Z1823,(R Z5227 u109 109),Z1823,Z1823⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z5790 u107 107) u109 109),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3863,(R (R Z6798 u68 68) u98 98),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4170 u84 84),Z6958,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z4910 u84 84),(R Z7736 u28 28),Z1118⟩,⟨Z2069,(R Z5368 u90 90),Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z6068,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4355 u117 117),Z7179,(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z7849 u52 52),(R Z1363 u28 28)⟩,⟨Z2403,Z5492,Z2403,Z2403⟩,⟨Z3521,(R Z6420 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z683,Z4650,(R Z7335 u98 98),Z683⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5143 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u99 99),Z5656,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3735,Z6692,Z3735,Z3735⟩⟩,⟨⟨Z909,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7578 u28 28),Z909⟩,⟨Z1871,(R Z5254 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z6818 u68 68),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3988 u76 76) u90 90),(R (R Z6831 u68 68) u98 98),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z4806 u76 76),(R Z7588 u28 28),(R Z915 u90 90)⟩,⟨Z1893,(R Z5264 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R (R Z4176 u84 84) u117 117),Z6979,Z247⟩,⟨Z1125,(R (R Z4917 u84 84) u117 117),(R (R Z7742 u28 28) u98 98),Z1125⟩,⟨(R Z2081 u120 120),(R (R Z5383 u90 90) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3320,Z6100,Z3320,Z3320⟩⟩,⟨⟨Z443,Z4375,Z7202,Z443⟩,⟨Z1372,(R (R Z5041 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5501,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3531,Z6440,Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z4670 u63 63) u127 127),(R Z7343 u28 28),Z695⟩,⟨Z1634,(R (R Z5158 u84 84) u107 107),Z1634,Z1634⟩,⟨(R Z2665 u99 99),(R (R Z5662 u63 63) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3754,(R Z6717 u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4019 u76 76) u109 109),(R Z6853 u68 68),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R Z4842 u76 76),(R Z7609 u98 98),(R Z969 u87 87)⟩,⟨Z1937,Z5296,Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4218 u107 107),(R Z7018 u99 99),(R u7 Z304 7)⟩,⟨Z1187,(R Z4945 u90 90),(R (R Z7761 u28 28) u52 52),Z1187⟩,⟨Z2196,(R Z5406 u90 90),Z2196,Z2196⟩,⟨Z3359,Z6188,Z3359,Z3359⟩⟩,⟨⟨Z515,Z4427,Z7234,Z515⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5068 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2490 80),Z5536,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3595,Z6500,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4732 u63 63) u127 127),Z7496,(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,(R (R Z5701 u63 63) u127 127),Z2741,Z2741⟩,⟨Z3789,(R Z6743 u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R Z6877 u68 68),(R u1 Z41 1)⟩,⟨Z1049,(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z7668 u99 99),Z1049⟩,⟨(R u7 Z1986 7),(R Z5322 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3114,Z5930,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z331 71),(R Z4268 u90 90),Z7049,(R u71 Z331 71)⟩,⟨Z1235,(R (R Z4978 u63 63) u127 127),(R Z7809 u98 98),Z1235⟩,⟨Z2260,Z5437,Z2260,Z2260⟩,⟨Z3425,Z6260,Z3425,Z3425⟩⟩,⟨⟨Z606,(R Z4524 u109 109),Z7261,Z606⟩,⟨Z1497,(R Z5089 u84 84),Z1497,Z1497⟩,⟨(R u121 Z2547 121),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z6560 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4759 u76 76) u84 84) u107 107),Z7521,(R u1 Z814 1)⟩,⟨Z1767,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1767,Z1767⟩,⟨(R u126 Z2818 126),(R Z5734 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R (R Z6769 u28 28) u68 68),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z157,(R Z4139 u84 84),Z6918,Z157⟩,⟨(R Z1101 u30 30),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z7709 u98 98),(R Z1101 u30 30)⟩,⟨(R u56 Z2036 56),(R Z5352 u90 90),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 Z3191 62),(R Z6016 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R Z7147 u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5011 u63 63) u127 127),(R (R Z7832 u52 52) u99 99),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2318,(R Z5475 u107 107),Z2318,Z2318⟩,⟨Z3458,Z6380,Z3458,Z3458⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7292 u52 52),(R Z650 u109 109)⟩,⟨Z1580,(R Z5116 u84 84),Z1580,Z1580⟩,⟨Z2626,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2626,Z2626⟩,⟨Z3689,(R Z6652 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R (R Z4783 u63 63) u76 76) u127 127),Z7557,Z864⟩,⟨Z1833,Z5235,Z1833,Z1833⟩,⟨(R u56 Z2894 56),(R Z5797 u107 107),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3874,(R Z6803 u68 68),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3995 u76 76),(R Z6835 u68 68),(R u1 Z13 1)⟩,⟨Z926,(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z7592 u28 28),Z926⟩,⟨Z1898,(R Z5279 u107 107),Z1898,Z1898⟩,⟨(R u121 Z2958 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R (R (R Z4187 u63 63) u84 84) u127 127),Z6988,Z270⟩,⟨(R u7 Z1132 7),Z4925,(R (R (R Z7746 u28 28) u52 52) u98 98),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,Z6120,Z3324,Z3324⟩⟩,⟨⟨(R Z462 u42 42),(R Z4388 u107 107),Z7212,(R Z462 u42 42)⟩,⟨Z1378,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1378,Z1378⟩,⟨(R (R Z2452 u107 107) u127 127),Z5509,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3547,Z6452,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4691 u63 63) u127 127),(R Z7359 u28 28),(R u7 Z719 7)⟩,⟨Z1639,(R (R Z5165 u84 84) u109 109),Z1639,Z1639⟩,⟨Z2706,(R Z5678 u107 107),Z2706,Z2706⟩,⟨Z3760,(R (R Z6723 u68 68) u98 98),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4030 u76 76),(R (R Z6859 u68 68) u98 98),(R u65 Z29 65)⟩,⟨Z982,(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R Z7616 u52 52) u99 99),Z982⟩,⟨Z1953,Z5301,Z1953,Z1953⟩,⟨(R u121 Z3046 121),(R Z5858 u117 117),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4231,Z7023,(R u7 Z314 7)⟩,⟨(R u56 Z1195 56),Z4953,(R (R Z7766 u28 28) u52 52),(R u56 Z1195 56)⟩,⟨Z2207,(R (R (R Z5417 u63 63) u90 90) u127 127),Z2207,Z2207⟩,⟨Z3376,(R Z6204 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4472,(R Z7241 u99 99),(R (R Z543 u76 76) u107 107)⟩,⟨Z1458,(R (R Z5074 u84 84) u90 90),Z1458,Z1458⟩,⟨(R u80 Z2500 80),(R (R Z5551 u107 107) u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3610,Z6515,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z788 80),(R Z4737 u76 76),Z7503,(R u80 Z788 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z5717 u107 107) u109 109),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3806,(R Z6751 u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4092 u109 109),(R Z6882 u68 68),(R u1 Z45 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z4877 u76 76) u109 109),(R Z7688 u28 28),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u122 122),(R Z5964 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u90 90) u107 107),Z7084,(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z4991,(R (R Z7815 u52 52) u98 98),(R u57 Z1245 57)⟩,⟨(R u106 Z2279 106),(R Z5445 u107 107),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3433,Z6276,Z3433,Z3433⟩⟩,⟨⟨Z618,(R (R Z4589 u107 107) u109 109),(R Z7267 u98 98),Z618⟩,⟨(R u126 Z1535 126),(R Z5095 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2581 u52 52),(R (R Z5597 u63 63) u127 127),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,Z6580,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7528 u28 28),(R u1 Z827 1)⟩,⟨Z1788,(R Z5213 u107 107),Z1788,Z1788⟩,⟨(R u56 Z2831 56),Z5741,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3841,(R Z6774 u68 68),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4154 u84 84) u107 107),Z6926,Z162⟩,⟨Z1106,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R (R Z7716 u52 52) u99 99),Z1106⟩,⟨(R u56 Z2044 56),(R Z5357 u90 90),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3199 126),Z6036,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u107 107),Z7159,(R u1 Z398 1)⟩,⟨Z1352,(R Z5027 u107 107),Z7841,Z1352⟩,⟨(R u62 Z2356 62),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3500,(R Z6395 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z670,(R Z4627 u109 109),Z7316,Z670⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5123 u84 84) u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2632,(R Z5639 u117 117),Z2632,Z2632⟩,⟨Z3703,Z6672,Z3703,Z3703⟩⟩,⟨⟨Z877,(R (R Z4788 u76 76) u90 90),Z7563,Z877⟩,⟨Z1861,(R Z5243 u117 117),Z1861,Z1861⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z5802 u107 107),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨Z3878,(R (R Z6808 u28 28) u68 68),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4002 u76 76),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z17 1)⟩,⟨Z940,(R Z4821 u76 76),(R Z7596 u28 28),Z940⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z5838,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,Z4195,(R (R Z6993 u28 28) u98 98),Z291⟩,⟨(R u7 Z1141 7),Z4930,(R (R Z7751 u28 28) u99 99),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5395 u90 90) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3328,Z6136,Z3328,Z3328⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4396,(R Z7217 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1389,(R Z5059 u84 84),Z1389,Z1389⟩,⟨Z2459,Z5521,Z2459,Z2459⟩,⟨Z3568,(R Z6468 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4707 u63 63) u127 127),(R Z7379 u99 99),(R u7 Z725 7)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3775,(R Z6728 u68 68),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R Z6865 u68 68) u99 99),(R u65 Z33 65)⟩,⟨Z1023,(R Z4853 u76 76),(R Z7625 u52 52),Z1023⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3071,(R (R Z5868 u63 63) u127 127),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4251 u63 63) u127 127),(R Z7036 u52 52),(R u71 Z318 71)⟩,⟨(R u56 Z1201 56),Z4959,(R Z7779 u99 99),(R u56 Z1201 56)⟩,⟨Z2242,(R Z5422 u107 107),Z2242,Z2242⟩,⟨Z3384,Z6220,Z3384,Z3384⟩⟩,⟨⟨Z550,Z4486,(R (R Z7249 u28 28) u98 98),Z550⟩,⟨(R Z1469 u30 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2512 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z6532,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4742 u76 76) u107 107),(R Z7512 u28 28),(R u80 Z800 80)⟩,⟨(R u65 Z1703 65),(R Z5196 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z5721 u107 107) u117 117),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3824,(R (R Z6757 u68 68) u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4120 u63 63) u127 127),Z6905,(R (R Z87 u68 68) u98 98)⟩,⟨Z1077,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z7693 u28 28),Z1077⟩,⟨(R u71 Z2007 71),(R Z5340 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3123 u122 122),(R Z5984 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4286 u90 90),(R Z7097 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z4997,(R Z7820 u99 99),(R u121 Z1274 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5455 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3443,Z6292,Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4594 u107 107),(R (R Z7276 u52 52) u99 99),Z625⟩,⟨(R u126 Z1546 126),(R Z5100 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2599,(R (R Z5607 u63 63) u127 127),Z2599,Z2599⟩,⟨Z3656,Z6600,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R Z4771 u76 76),(R Z7541 u98 98),(R u65 Z843 65)⟩,⟨Z1819,Z5220,Z1819,Z1819⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3860,(R Z6795 u68 68),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4164 u84 84),Z6955,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z4906 u84 84),Z7727,Z1114⟩,⟨Z2058,(R (R Z5364 u90 90) u107 107),Z2058,Z2058⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6056,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4344,Z7175,(R u65 Z421 65)⟩,⟨Z1359,(R Z5031 u109 109),(R Z7846 u52 52),Z1359⟩,⟨(R u62 Z2368 62),Z5488,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3512,Z6408,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7329,(R u80 Z679 80)⟩,⟨Z1606,(R (R Z5139 u84 84) u107 107),Z1606,Z1606⟩,⟨Z2640,(R (R Z5652 u63 63) u127 127),Z2640,Z2640⟩,⟨Z3722,(R Z6684 u52 52),Z3722,Z3722⟩⟩,⟨⟨Z885,(R (R Z4793 u76 76) u90 90),(R Z7568 u28 28),Z885⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),(R Z5249 u107 107),(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨(R u57 Z2941 57),(R (R Z5807 u107 107) u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3939 u107 107),(R Z6814 u68 68),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4015 u76 76) u107 107),(R (R Z6845 u28 28) u68 68),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4832 u76 76),Z7604,(R (R Z964 u84 84) u87 87)⟩,⟨Z1928,(R Z5290 u109 109),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5843 u117 117),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,Z4203,(R Z7011 u98 98),Z295⟩,⟨(R u7 Z1148 7),(R Z4937 u90 90),(R Z7755 u28 28),(R u7 Z1148 7)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5401 u90 90),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3351,Z6168,Z3351,Z3351⟩⟩,⟨⟨Z503,(R (R Z4418 u63 63) u127 127),Z7224,Z503⟩,⟨Z1393,(R (R Z5064 u84 84) u107 107),Z1393,Z1393⟩,⟨(R (R Z2480 u16 16) u64 64),Z5530,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3589,(R Z6488 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7489,(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2731,Z5691,Z2731,Z2731⟩,⟨Z3783,(R Z6737 u68 68),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4063,(R (R Z6872 u52 52) u68 68),(R u1 Z37 1)⟩,⟨Z1038,(R (R (R Z4868 u76 76) u107 107) u109 109),Z7639,Z1038⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5316 u90 90),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z5906,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u90 90),Z7041,(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z4968,(R (R Z7800 u98 98) u99 99),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2250,(R Z5427 u117 117),Z2250,Z2250⟩,⟨Z3390,Z6244,Z3390,Z3390⟩⟩,⟨⟨(R Z570 u28 28),(R Z4500 u117 117),(R Z7253 u28 28),(R Z570 u28 28)⟩,⟨Z1485,(R (R Z5083 u84 84) u90 90),Z1485,Z1485⟩,⟨(R u57 Z2524 57),(R (R Z5571 u63 63) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R Z6551 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4751 u76 76) u84 84),Z7517,(R u80 (R Z807 u76 76) 80)⟩,⟨Z1718,(R Z5201 u90 90),Z1718,Z1718⟩,⟨(R u62 Z2790 62),(R (R Z5728 u109 109) u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3828,(R (R Z6762 u52 52) u68 68),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4130 u84 84),Z6912,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z4887 u76 76),(R Z7698 u99 99),Z1089⟩,⟨(R u71 Z2019 71),(R Z5346 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6000 u68 68) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4300 u90 90) u117 117),(R Z7132 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1280 121),(R Z5004 u109 109),(R Z7826 u99 99),(R u121 Z1280 121)⟩,⟨Z2308,Z5462,Z2308,Z2308⟩,⟨Z3451,Z6360,Z3451,Z3451⟩⟩,⟨⟨Z637,(R Z4604 u107 107),Z7284,Z637⟩,⟨Z1574,(R (R Z5111 u84 84) u117 117),Z1574,Z1574⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3666,(R Z6628 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4776 u76 76) u109 109),(R Z7547 u99 99),(R u65 Z853 65)⟩,⟨Z1825,Z5229,Z1825,Z1825⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3864,(R (R Z6799 u68 68) u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4171 u84 84),(R Z6961 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z4912 u84 84) u107 107),(R Z7737 u28 28),Z1119⟩,⟨Z2071,(R (R Z5369 u90 90) u117 117),Z2071,Z2071⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6076 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4356 u117 117),Z7182,(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5036,Z7850,(R Z1364 u28 28)⟩,⟨Z2406,(R (R Z5493 u63 63) u127 127),Z2406,Z2406⟩,⟨Z3524,(R Z6424 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z686,Z4654,(R Z7336 u99 99),Z686⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5144 u84 84) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2661,Z5657,Z2661,Z2661⟩,⟨Z3737,Z6700,Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4801 u76 76),(R Z7581 u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5257 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u57 Z2945 57),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R Z6821 u68 68) u98 98),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u76 76),(R (R Z6832 u68 68) u99 99),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4807 u76 76),(R (R Z7589 u28 28) u98 98),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,Z5266,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R Z4182 u84 84),(R Z6980 u52 52),Z267⟩,⟨Z1126,(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7743 u28 28) u98 98),Z1126⟩,⟨(R Z2082 u120 120),(R (R Z5384 u90 90) u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3321,Z6104,Z3321,Z3321⟩⟩,⟨⟨Z446,Z4376,Z7203,Z446⟩,⟨Z1373,Z5045,Z1373,Z1373⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5502 u63 63) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3534,(R Z6444 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4671 u63 63) u127 127),(R (R Z7354 u28 28) u98 98),(R Z703 u110 110)⟩,⟨(R u80 Z1635 80),(R (R Z5159 u84 84) u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2694,(R (R Z5672 u107 107) u109 109),Z2694,Z2694⟩,⟨Z3756,(R Z6718 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u76 76) u109 109),(R (R (R Z6856 u68 68) u98 98) u99 99),(R u65 Z26 65)⟩,⟨Z971,(R Z4843 u76 76),(R Z7613 u99 99),Z971⟩,⟨Z1939,(R (R Z5297 u63 63) u127 127),Z1939,Z1939⟩,⟨(R u57 Z3032 57),(R (R Z5852 u63 63) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4223 u109 109),(R Z7019 u99 99),(R u7 Z305 7)⟩,⟨(R u56 Z1189 56),(R Z4946 u90 90),(R Z7763 u28 28),(R u56 Z1189 56)⟩,⟨Z2198,(R (R (R Z5407 u63 63) u90 90) u127 127),Z2198,Z2198⟩,⟨Z3372,Z6192,Z3372,Z3372⟩⟩,⟨⟨Z519,(R Z4434 u107 107),Z7235,Z519⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5071 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2497,(R Z5538 u117 117),Z2497,Z2497⟩,⟨Z3596,(R Z6504 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R Z4734 u76 76),Z7497,(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R (R Z5183 u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2743,(R Z5703 u117 117),Z2743,Z2743⟩,⟨Z3801,(R Z6744 u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R Z6878 u68 68),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z4874 u76 76) u107 107),(R Z7669 u99 99),Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3115,Z5942,Z3115,Z3115⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4272 u90 90),Z7052,(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1239 57),Z4980,(R (R Z7810 u52 52) u98 98),(R u57 Z1239 57)⟩,⟨Z2261,Z5438,Z2261,Z2261⟩,⟨Z3427,(R Z6264 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z609,Z4528,Z7262,Z609⟩,⟨Z1498,(R Z5090 u84 84),Z1498,Z1498⟩,⟨(R u121 Z2548 121),(R (R Z5586 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z6568 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4760 u76 76) u84 84) u109 109),(R Z7525 u28 28),(R u1 Z817 1)⟩,⟨Z1773,Z5209,Z1773,Z1773⟩,⟨(R (R Z2821 u117 117) u120 120),Z5736,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3835,(R Z6770 u68 68),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z158,(R Z4142 u84 84),Z6919,Z158⟩,⟨(R Z1102 u30 30),(R (R Z4894 u76 76) u117 117),(R Z7713 u99 99),(R Z1102 u30 30)⟩,⟨(R u56 Z2038 56),(R (R Z5354 u90 90) u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6020 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4319,(R Z7153 u99 99),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5021 u107 107) u109 109),Z7834,(R Z1312 u28 28)⟩,⟨Z2319,(R Z5476 u107 107),Z2319,Z2319⟩,⟨Z3488,Z6384,Z3488,Z3488⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4619 u63 63) u107 107) u127 127),Z7308,(R Z651 u109 109)⟩,⟨Z1585,(R (R Z5118 u84 84) u107 107),Z1585,Z1585⟩,⟨Z2629,Z5632,Z2629,Z2629⟩,⟨Z3690,Z6656,Z3690,Z3690⟩⟩,⟨⟨Z868,(R (R Z4785 u76 76) u90 90),(R Z7559 u52 52),Z868⟩,⟨Z1836,Z5236,Z1836,Z1836⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z5798 u107 107) u117 117),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3875,(R (R Z6804 u52 52) u68 68),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3996 u76 76),(R (R Z6837 u52 52) u68 68),(R u1 Z14 1)⟩,⟨Z932,(R Z4815 u76 76),(R Z7593 u28 28),Z932⟩,⟨(R Z1920 u117 117),(R Z5280 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z271,(R (R (R Z4188 u63 63) u84 84) u127 127),Z6989,Z271⟩,⟨(R u7 Z1135 7),Z4926,(R (R Z7747 u28 28) u98 98),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,Z6124,Z3325,Z3325⟩⟩,⟨⟨(R Z465 u42 42),(R Z4390 u109 109),(R Z7213 u52 52),(R Z465 u42 42)⟩,⟨Z1384,(R (R Z5056 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5510,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3563,(R Z6456 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),(R Z4696 u117 117),Z7367,(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),(R (R Z5166 u84 84) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2713 u120 120),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3762,(R (R Z6724 u68 68) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u76 76),(R (R Z6860 u68 68) u98 98),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4850 u76 76) u107 107),Z7620,(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,(R (R Z5302 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u121 Z3048 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4239 u117 117),Z7024,(R u7 Z315 7)⟩,⟨(R u56 Z1197 56),Z4955,(R Z7767 u28 28),(R u56 Z1197 56)⟩,⟨Z2210,Z5418,Z2210,Z2210⟩,⟨Z3378,(R Z6208 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4478 u107 107),Z7244,(R (R Z544 u76 76) u107 107)⟩,⟨Z1459,(R (R Z5075 u84 84) u90 90),Z1459,Z1459⟩,⟨(R Z2501 u110 110),(R Z5552 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3611,Z6516,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z794 80),(R Z4738 u76 76),Z7506,(R u80 Z794 80)⟩,⟨(R u1 Z1677 1),(R Z5193 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2777 62),(R Z5718 u107 107),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3808,(R Z6753 u68 68),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4096,(R (R Z6883 u52 52) u68 68),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R (R Z4878 u76 76) u109 109),(R (R Z7689 u28 28) u98 98),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u122 122),(R Z5968 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4280 u90 90) u107 107),(R Z7088 u99 99),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z4993 u107 107),(R (R Z7817 u52 52) u98 98),(R u57 Z1248 57)⟩,⟨(R u106 Z2280 106),(R Z5446 u109 109),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3434,Z6280,Z3434,Z3434⟩⟩,⟨⟨Z620,(R (R Z4590 u107 107) u109 109),(R Z7268 u98 98),Z620⟩,⟨(R u126 Z1536 126),(R Z5096 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2582 u52 52),(R Z5600 u109 109),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3647,Z6584,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4766 u76 76) u84 84),(R Z7530 u28 28),(R u1 Z828 1)⟩,⟨Z1790,Z5215,Z1790,Z1790⟩,⟨Z2838,(R (R Z5742 u63 63) u127 127),Z2838,Z2838⟩,⟨Z3854,(R (R Z6777 u52 52) u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4159 u84 84) u109 109),Z6929,Z163⟩,⟨Z1108,(R (R (R Z4903 u63 63) u76 76) u127 127),Z7720,Z1108⟩,⟨(R u56 Z2047 56),(R (R Z5359 u90 90) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3201 126),Z6040,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4339 u109 109),Z7169,(R u1 Z404 1)⟩,⟨Z1353,(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7842 u52 52),Z1353⟩,⟨(R u62 Z2358 62),(R Z5481 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3501,Z6397,Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4628 u109 109),(R Z7322 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5125 u84 84),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z5642 u63 63) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,Z6673,Z3716,Z3716⟩⟩,⟨⟨Z879,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7564 u52 52),Z879⟩,⟨(R (R Z1865 u98 98) u99 99),Z5245,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z5803 u107 107) u117 117),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z3879,(R (R Z6810 u68 68) u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4003 u76 76),(R (R Z6842 u28 28) u68 68),(R u1 Z18 1)⟩,⟨Z942,(R (R (R Z4825 u63 63) u76 76) u127 127),(R Z7598 u99 99),Z942⟩,⟨Z1924,(R Z5285 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z5839 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,Z4196,(R Z6995 u28 28),Z292⟩,⟨(R u7 Z1143 7),Z4931,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z1143 7)⟩,⟨(R u106 Z2166 106),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3335,(R Z6144 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z493,Z4402,Z7218,Z493⟩,⟨Z1390,(R Z5060 u84 84),Z1390,Z1390⟩,⟨(R Z2475 u64 64),(R Z5524 u109 109),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z6472,Z3569,Z3569⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4716 u117 117),Z7387,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1646 80),(R Z5172 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5687,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3776,(R Z6731 u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R Z6866 u68 68) u99 99),(R u65 Z34 65)⟩,⟨Z1027,(R Z4854 u76 76),Z7627,Z1027⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5312 u63 63) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4252 u63 63) u127 127),Z7037,(R u71 Z319 71)⟩,⟨Z1203,Z4964,Z7791,Z1203⟩,⟨Z2247,(R Z5423 u109 109),Z2247,Z2247⟩,⟨Z3385,Z6224,Z3385,Z3385⟩⟩,⟨⟨Z555,Z4490,(R (R Z7250 u28 28) u99 99),Z555⟩,⟨(R Z1470 u30 30),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2515 57),(R Z5560 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,(R Z6536 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z804 80),(R Z4746 u76 76),Z7513,(R u80 Z804 80)⟩,⟨(R u65 Z1704 65),(R Z5197 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3825,(R Z6759 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u84 84),Z6906,Z88⟩,⟨Z1079,(R Z4883 u76 76),(R Z7694 u28 28),Z1079⟩,⟨(R u71 Z2012 71),(R Z5341 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3124,(R Z5988 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4288 u90 90),Z7114,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),(R Z4998 u117 117),(R Z7823 u99 99),(R u121 Z1276 121)⟩,⟨Z2297,(R Z5456 u109 109),Z2297,Z2297⟩,⟨Z3445,Z6352,Z3445,Z3445⟩⟩,⟨⟨Z626,(R Z4598 u107 107),Z7278,Z626⟩,⟨Z1553,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z5618 u107 107),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3658,(R (R Z6604 u98 98) u99 99),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),(R Z4772 u76 76),(R Z7542 u98 98),(R u65 Z845 65)⟩,⟨Z1820,(R (R Z5221 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z5752 u63 63) u127 127),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3861,(R (R Z6796 u28 28) u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4166 u84 84),Z6956,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z4907 u84 84),(R Z7728 u52 52),Z1115⟩,⟨Z2061,(R (R Z5365 u90 90) u109 109),Z2061,Z2061⟩,⟨(R u126 Z3302 126),Z6060,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,Z7176,(R u65 Z422 65)⟩,⟨Z1360,(R (R Z5032 u109 109) u117 117),Z7847,Z1360⟩,⟨Z2401,Z5489,Z2401,Z2401⟩,⟨Z3515,(R Z6412 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7330 u52 52),(R u80 Z680 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5140 u84 84) u109 109),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2643,(R Z5654 u107 107),Z2643,Z2643⟩,⟨Z3732,Z6688,Z3732,Z3732⟩⟩,⟨⟨Z887,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7576 u52 52),Z887⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z5250 u109 109),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u57 Z2942 57),(R Z5809 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3974 u76 76),(R Z6815 u68 68),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u76 76) u107 107),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u65 Z22 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4837 u63 63) u76 76) u127 127),(R (R Z7605 u98 98) u99 99),(R (R Z966 u84 84) u87 87)⟩,⟨Z1929,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1929,Z1929⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5845,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,Z4206,(R Z7015 u98 98),Z296⟩,⟨(R u7 Z1149 7),(R Z4941 u90 90),(R (R Z7757 u28 28) u52 52),(R u7 Z1149 7)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3352,Z6172,Z3352,Z3352⟩⟩,⟨⟨Z509,(R (R Z4419 u63 63) u127 127),(R Z7225 u52 52),Z509⟩,⟨Z1427,(R (R Z5065 u84 84) u109 109),Z1427,Z1427⟩,⟨Z2485,(R (R Z5531 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3591,Z6492,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7491 u28 28),(R u71 Z742 71)⟩,⟨(R u80 Z1652 80),(R Z5178 u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2732,(R (R Z5692 u63 63) u127 127),Z2732,Z2732⟩,⟨Z3784,(R (R Z6738 u28 28) u68 68),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R Z6874 u68 68),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z4869 u76 76) u107 107),(R Z7641 u52 52),Z1044⟩,⟨Z1977,(R (R Z5318 u90 90) u107 107),Z1977,Z1977⟩,⟨Z3105,Z5910,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),Z7042,(R u71 Z326 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z4970 u107 107),(R (R (R Z7801 u52 52) u98 98) u99 99),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2251,(R (R Z5430 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3412,Z6248,Z3412,Z3412⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4510 u63 63) u127 127),(R Z7254 u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1487,(R (R Z5086 u84 84) u90 90),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R (R Z5576 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3621,(R Z6552 u28 28),Z3621,Z3621⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7518,(R u80 (R Z809 u76 76) 80)⟩,⟨Z1724,(R Z5202 u90 90),Z1724,Z1724⟩,⟨(R u62 Z2792 62),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3829,(R Z6766 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4135 u84 84),Z6913,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R Z7705 u98 98) u99 99),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5347 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6004 u68 68) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4308 u90 90),(R Z7133 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1282 u90 90),Z5005,(R Z7827 u99 99),(R Z1282 u90 90)⟩,⟨Z2310,(R (R Z5463 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3452,(R Z6364 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z646,(R (R Z4608 u107 107) u117 117),Z7287,Z646⟩,⟨(R Z1577 u63 63),(R Z5113 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z5625 u109 109),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3668,(R Z6632 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R Z4778 u76 76),(R Z7548 u99 99),(R u65 Z854 65)⟩,⟨Z1827,(R Z5231 u117 117),Z1827,Z1827⟩,⟨(R u56 Z2881 56),(R (R Z5794 u107 107) u109 109),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3866,(R Z6800 u68 68),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),Z6968,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z4913 u84 84) u109 109),(R Z7738 u28 28),Z1121⟩,⟨(R Z2077 u120 120),(R Z5371 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,Z6080,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),Z4364,Z7184,(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5037,(R Z7851 u52 52),(R Z1365 u28 28)⟩,⟨Z2408,(R Z5495 u117 117),Z2408,Z2408⟩,⟨Z3527,Z6428,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z689 80),(R Z4659 u117 117),Z7337,(R u80 Z689 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5146 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2662 u99 99),Z5658,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3738,Z6708,Z3738,Z3738⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4802 u76 76),Z7583,(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R Z5260 u109 109),Z1876,Z1876⟩,⟨(R u57 Z2946 57),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3982 u76 76),(R (R Z6822 u68 68) u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3992 u76 76),(R Z6833 u68 68),(R u1 Z11 1)⟩,⟨Z917,(R Z4808 u76 76),(R (R Z7590 u28 28) u99 99),Z917⟩,⟨Z1895,(R (R Z5267 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z6986,Z268⟩,⟨Z1127,(R Z4921 u90 90),(R (R Z7744 u28 28) u98 98),Z1127⟩,⟨Z2083,(R (R Z5385 u90 90) u107 107),Z2083,Z2083⟩,⟨Z3322,Z6108,Z3322,Z3322⟩⟩,⟨⟨Z452,Z4380,Z7204,Z452⟩,⟨Z1375,(R (R Z5046 u63 63) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3545,Z6445,Z3545,Z3545⟩⟩,⟨⟨Z705,(R (R Z4672 u63 63) u127 127),(R Z7357 u28 28),Z705⟩,⟨Z1637,(R (R Z5163 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2695,(R Z5673 u107 107),Z2695,Z2695⟩,⟨Z3758,(R Z6719 u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R (R Z6857 u68 68) u98 98),(R u65 Z27 65)⟩,⟨Z973,(R (R Z4845 u76 76) u117 117),(R Z7614 u99 99),Z973⟩,⟨Z1942,Z5298,Z1942,Z1942⟩,⟨(R u57 Z3033 57),(R Z5853 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4224 u109 109),(R Z7021 u99 99),(R u7 Z309 7)⟩,⟨(R u56 Z1191 56),(R Z4950 u90 90),(R (R Z7764 u28 28) u52 52),(R u56 Z1191 56)⟩,⟨Z2200,(R (R (R Z5411 u63 63) u90 90) u127 127),Z2200,Z2200⟩,⟨Z3373,(R Z6196 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4466 u63 63) u127 127),Z7237,(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2498 80),Z5540,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3608,(R Z6508 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4735 u76 76) u90 90),(R Z7499 u52 52),(R u71 Z751 71)⟩,⟨(R u1 Z1668 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2744,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2744,Z2744⟩,⟨Z3803,(R Z6748 u68 68),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u107 107),(R (R Z6879 u52 52) u68 68),(R u1 Z43 1)⟩,⟨(R Z1070 u87 87),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R (R Z7671 u52 52) u99 99),(R Z1070 u87 87)⟩,⟨(R u7 Z1990 7),(R Z5325 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3116,(R Z5956 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z334,(R (R Z4277 u90 90) u107 107),Z7055,Z334⟩,⟨(R u57 Z1242 57),(R Z4982 u107 107),(R Z7812 u98 98),(R u57 Z1242 57)⟩,⟨Z2262,(R (R Z5442 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3428,(R Z6268 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z612,(R Z4539 u117 117),(R (R Z7265 u98 98) u99 99),Z612⟩,⟨Z1499,(R Z5091 u84 84),Z1499,Z1499⟩,⟨Z2560,(R Z5589 u107 107),Z2560,Z2560⟩,⟨Z3642,(R Z6572 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4761 u76 76) u84 84),(R Z7526 u28 28),(R u1 Z819 1)⟩,⟨Z1779,Z5210,Z1779,Z1779⟩,⟨Z2825,(R (R Z5737 u63 63) u127 127),Z2825,Z2825⟩,⟨Z3837,(R (R Z6771 u68 68) u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z160,(R Z4146 u84 84),Z6920,Z160⟩,⟨Z1103,(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z7714 u99 99),Z1103⟩,⟨Z2041,(R (R Z5355 u90 90) u109 109),Z2041,Z2041⟩,⟨(R u126 Z3195 126),(R (R Z6024 u52 52) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4322,(R Z7154 u99 99),(R u1 Z395 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5022 u107 107),(R Z7835 u52 52),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2320,(R (R Z5477 u107 107) u117 117),Z2320,Z2320⟩,⟨Z3491,Z6387,Z3491,Z3491⟩⟩,⟨⟨Z652,(R (R (R Z4620 u63 63) u107 107) u127 127),Z7309,Z652⟩,⟨Z1591,(R Z5120 u84 84),Z1591,Z1591⟩,⟨Z2630,(R Z5634 u117 117),Z2630,Z2630⟩,⟨Z3691,Z6660,Z3691,Z3691⟩⟩,⟨⟨Z873,(R (R Z4786 u76 76) u90 90),Z7560,Z873⟩,⟨(R Z1839 u52 52),(R Z5238 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z5800 u107 107),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3876,(R Z6805 u68 68),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3998 u76 76),(R (R Z6839 u28 28) u68 68),(R u1 Z15 1)⟩,⟨Z935,(R (R Z4818 u76 76) u109 109),(R Z7594 u28 28),Z935⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5281 u107 107) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R Z4191 u90 90),(R Z6990 u52 52),Z288⟩,⟨(R u7 Z1137 7),(R Z4928 u107 107),(R (R Z7749 u28 28) u99 99),(R u7 Z1137 7)⟩,⟨(R Z2105 u42 42),(R (R Z5390 u90 90) u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3326,Z6128,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z473 106),(R Z4391 u109 109),Z7214,(R u106 Z473 106)⟩,⟨Z1385,(R (R Z5057 u84 84) u90 90),Z1385,Z1385⟩,⟨Z2454,(R Z5513 u109 109),Z2454,Z2454⟩,⟨Z3564,Z6460,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R (R Z7375 u52 52) u98 98),(R u7 Z722 7)⟩,⟨(R u80 Z1642 80),(R (R Z5167 u84 84) u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5682 u109 109),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,(R Z6725 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u76 76),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4851 u76 76) u109 109),Z7623,(R (R Z994 u28 28) u52 52)⟩,⟨Z1960,(R (R Z5306 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z3059 121),(R (R Z5862 u63 63) u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4240 u117 117),Z7026,(R u7 Z316 7)⟩,⟨Z1199,(R Z4957 u107 107),(R (R Z7768 u28 28) u52 52),Z1199⟩,⟨Z2212,Z5419,Z2212,Z2212⟩,⟨Z3380,Z6212,Z3380,Z3380⟩⟩,⟨⟨(R Z545 u107 107),(R Z4483 u109 109),Z7245,(R Z545 u107 107)⟩,⟨Z1461,(R (R Z5076 u84 84) u90 90),Z1461,Z1461⟩,⟨Z2507,(R Z5553 u107 107),Z2507,Z2507⟩,⟨Z3613,Z6524,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z798 80),(R Z4739 u76 76),Z7508,(R u80 Z798 80)⟩,⟨(R u1 Z1678 1),(R Z5194 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2780 62),(R Z5719 u107 107),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3809,(R (R Z6754 u28 28) u68 68),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),Z6901,(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z4879 u76 76) u109 109) u117 117),(R (R Z7690 u28 28) u99 99),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5338 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u122 122),(R Z5976 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4283 u90 90) u109 109),Z7091,(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z4994 u109 109),(R Z7818 u99 99),(R u57 Z1250 57)⟩,⟨(R u106 Z2282 106),Z5447,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3437,Z6284,Z3437,Z3437⟩⟩,⟨⟨Z621,(R (R Z4591 u107 107) u109 109),(R Z7273 u99 99),Z621⟩,⟨(R u126 Z1541 126),(R Z5097 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2586 u52 52),Z5601,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3649,Z6592,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z7535,(R u1 Z830 1)⟩,⟨Z1791,Z5216,Z1791,Z1791⟩,⟨(R Z2851 u63 63),(R (R Z5746 u63 63) u127 127),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3858,(R Z6793 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4160 u84 84) u109 109),Z6931,Z164⟩,⟨Z1109,(R Z4904 u84 84),Z7723,Z1109⟩,⟨Z2052,(R Z5361 u90 90),Z2052,Z2052⟩,⟨(R u126 Z3203 126),Z6048,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4340 u109 109),Z7171,(R u65 Z415 65)⟩,⟨Z1355,(R Z5029 u109 109),Z7843,Z1355⟩,⟨(R u62 Z2362 62),(R (R Z5484 u109 109) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,Z6400,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4635 u109 109) u117 117),(R Z7325 u99 99),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z5646 u63 63) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3718,Z6675,Z3718,Z3718⟩⟩,⟨⟨Z882,(R (R (R Z4791 u76 76) u90 90) u109 109),Z7565,Z882⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R Z5246 u63 63) u127 127),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨(R u57 Z2938 57),(R Z5805 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,(R (R Z6811 u68 68) u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4006 u76 76),(R (R Z6843 u28 28) u68 68),(R u65 Z19 65)⟩,⟨Z943,(R Z4827 u76 76),Z7601,Z943⟩,⟨Z1925,(R Z5287 u109 109),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u122 122),Z5841,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z293,Z4199,(R Z6996 u28 28),Z293⟩,⟨(R u7 Z1145 7),(R Z4933 u117 117),(R (R Z7753 u28 28) u99 99),(R u7 Z1145 7)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5397 u90 90),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3337,Z6148,Z3337,Z3337⟩⟩,⟨⟨Z497,(R Z4408 u117 117),(R Z7220 u99 99),Z497⟩,⟨Z1391,(R Z5061 u84 84),Z1391,Z1391⟩,⟨(R (R Z2477 u16 16) u64 64),Z5525,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3570,Z6476,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7390 u52 52),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5174 u84 84) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2722,Z5688,Z2722,Z2722⟩,⟨Z3778,(R Z6734 u68 68),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4052 u84 84),(R (R (R Z6867 u52 52) u68 68) u99 99),Z35⟩,⟨Z1030,(R (R Z4855 u76 76) u117 117),(R Z7628 u52 52),Z1030⟩,⟨(R Z1974 u110 110),(R Z5314 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5890,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4256 u90 90),Z7039,(R u71 Z320 71)⟩,⟨Z1222,(R (R Z4965 u63 63) u127 127),(R (R Z7798 u98 98) u99 99),Z1222⟩,⟨Z2248,Z5425,Z2248,Z2248⟩,⟨Z3386,Z6232,Z3386,Z3386⟩⟩,⟨⟨Z561,Z4494,(R Z7251 u28 28),Z561⟩,⟨(R Z1472 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2516 57),(R Z5561 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,(R (R Z6544 u28 28) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4747 u76 76) u117 117),(R Z7515 u99 99),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5199 u90 90) u107 107),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5725 u109 109),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3826,(R Z6760 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4123 u84 84),(R Z6909 u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z4884 u76 76),(R (R Z7695 u28 28) u52 52),Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5343 u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z5992 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4292 u90 90),(R Z7118 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5001 u63 63) u127 127),(R Z7824 u99 99),(R u121 Z1277 121)⟩,⟨Z2299,Z5457,Z2299,Z2299⟩,⟨Z3446,Z6356,Z3446,Z3446⟩⟩,⟨⟨Z628,(R Z4602 u107 107),Z7279,Z628⟩,⟨Z1554,(R (R Z5106 u84 84) u107 107),Z1554,Z1554⟩,⟨(R Z2608 u122 122),(R Z5619 u107 107),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3661,(R Z6616 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z4773 u76 76),(R Z7543 u98 98),(R u65 Z849 65)⟩,⟨Z1822,Z5224,Z1822,Z1822⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z5789 u107 107) u109 109),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3862,(R Z6797 u68 68),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4167 u84 84),(R Z6957 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R Z4908 u84 84),(R Z7732 u52 52),Z1116⟩,⟨Z2067,(R Z5366 u90 90),Z2067,Z2067⟩,⟨(R u126 Z3303 126),(R Z6064 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4352,(R Z7178 u28 28),(R u65 Z424 65)⟩,⟨Z1361,(R Z5034 u109 109),(R Z7848 u52 52),Z1361⟩,⟨Z2402,(R Z5490 u117 117),Z2402,Z2402⟩,⟨Z3519,Z6416,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7333 u28 28),(R u80 Z681 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5141 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z5655 u109 109),Z2646,Z2646⟩,⟨Z3733,Z6689,Z3733,Z3733⟩⟩,⟨⟨Z897,(R (R Z4797 u76 76) u90 90),Z7577,Z897⟩,⟨(R (R Z1870 u68 68) u98 98),Z5251,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u57 Z2943 57),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3976 u76 76),(R (R Z6816 u52 52) u68 68),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4017 u76 76) u109 109),(R (R Z6847 u28 28) u68 68),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4838 u76 76),(R Z7607 u98 98),(R Z967 u84 84)⟩,⟨Z1931,Z5292,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R (R Z5846 u63 63) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,Z4208,(R Z7016 u99 99),Z297⟩,⟨Z1182,(R (R Z4943 u90 90) u107 107),(R Z7759 u28 28),Z1182⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R Z5403 u90 90),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3353,Z6180,Z3353,Z3353⟩⟩,⟨⟨Z512,(R (R Z4420 u63 63) u127 127),Z7227,Z512⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5066 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2487 80),(R Z5534 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3593,(R Z6495 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4730 u63 63) u127 127),Z7492,(R u71 Z745 71)⟩,⟨Z1654,(R (R Z5179 u84 84) u117 117),Z1654,Z1654⟩,⟨Z2735,(R (R Z5697 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3786,(R (R Z6740 u68 68) u98 98),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4067,(R Z6875 u68 68),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z4870 u76 76) u107 107),(R (R Z7650 u28 28) u52 52),Z1046⟩,⟨(R u7 Z1981 7),(R Z5320 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,Z5918,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),(R Z7043 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z4971 u109 109),(R (R Z7806 u52 52) u98 98),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2252,Z5431,Z2252,Z2252⟩,⟨Z3417,Z6252,Z3417,Z3417⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4518 u107 107),(R (R Z7255 u28 28) u52 52),(R (R Z572 u16 16) u28 28)⟩,⟨Z1495,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R Z5577 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z6555 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4754 u76 76) u84 84),Z7519,(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1734 u42 42),(R (R Z5204 u90 90) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2815 126),Z5732,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,(R Z6767 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4136 u84 84),Z6914,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4889 u76 76),(R Z7707 u98 98),(R Z1098 u30 30)⟩,⟨(R Z2024 u99 99),(R (R Z5348 u90 90) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 Z3181 62),(R Z6008 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7134 u28 28),(R u71 Z370 71)⟩,⟨Z1296,Z5007,(R (R Z7828 u52 52) u99 99),Z1296⟩,⟨Z2313,(R (R Z5473 u107 107) u109 109),Z2313,Z2313⟩,⟨Z3454,Z6368,Z3454,Z3454⟩⟩,⟨⟨(R Z647 u109 109),(R Z4614 u107 107),Z7289,(R Z647 u109 109)⟩,⟨(R Z1578 u63 63),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2613,(R Z5626 u109 109),Z2613,Z2613⟩,⟨Z3672,(R Z6636 u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4780 u76 76) u117 117),(R (R Z7550 u52 52) u99 99),(R u65 Z856 65)⟩,⟨Z1829,Z5233,Z1829,Z1829⟩,⟨(R u56 Z2882 56),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3868,(R Z6801 u68 68),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4174 u84 84) u117 117),Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R Z4914 u84 84),(R (R Z7739 u28 28) u52 52),Z1123⟩,⟨(R Z2079 u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3318,Z6084,Z3318,Z3318⟩⟩,⟨⟨Z436,(R (R Z4366 u63 63) u127 127),Z7185,Z436⟩,⟨Z1368,(R Z5038 u117 117),Z1368,Z1368⟩,⟨(R Z2425 u63 63),Z5497,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3528,Z6432,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z690 80),(R Z4660 u117 117),Z7338,(R u80 Z690 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u99 99),(R Z5659 u117 117),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3739,(R Z6709 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4804 u76 76) u107 107),Z7584,(R Z913 u84 84)⟩,⟨Z1879,Z5261,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z5817 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3983 u76 76),(R Z6825 u68 68),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37731 ok37731)
