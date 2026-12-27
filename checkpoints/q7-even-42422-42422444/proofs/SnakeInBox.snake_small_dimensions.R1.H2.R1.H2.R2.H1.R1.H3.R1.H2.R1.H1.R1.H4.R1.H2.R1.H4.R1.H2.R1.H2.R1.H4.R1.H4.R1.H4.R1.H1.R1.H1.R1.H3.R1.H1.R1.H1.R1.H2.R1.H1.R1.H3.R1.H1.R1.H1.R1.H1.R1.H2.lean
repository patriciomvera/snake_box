import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16476 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351037157440) (lf 155653) (lf 155653)) (node (lf 8707709976289488437388) (lf 90169349013516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 58830449360938) (lf 15033491542)) (node (node (lf 112711552966797) (lf 116555346788436) (lf 112711552966797) (lf 112711552966797)) (lf 125908377182403) (lf 2056429) (lf 1035951070067343388)) (node (node (lf 972865490509791368) (lf 1103472078054785036) (lf 972865490509791368) (lf 972865490509791368)) (lf 14966972619) (lf 3227975) (lf 116553870164020)) (node (node (lf 11476983971) (lf 1130512369530224682) (lf 11476983971) (lf 11476983971)) (lf 14832738461) (lf 9329115188) (lf 131954818023478))) (node (node (node (lf 1597603) (lf 131949449314368) (lf 1597603) (lf 1597603)) (node (lf 132503030833297) (lf 7453205263087864905748) (lf 132503030833297) (lf 132503030833297)) (lf 16040902862) (lf 131956428857456)) (node (node (lf 1695879) (lf 119853881704534) (lf 1695879) (lf 1695879)) (lf 12027736546106338197510) (lf 966766) (lf 94562295398444)) (node (node (lf 18143888236565) (lf 1130512368053829652) (lf 18143888236565) (lf 18143888236565)) (lf 6107586627) (lf 3187075) (lf 13422641204)) (node (node (lf 1026915284114751620) (lf 16845979722) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1153045214430691488) (lf 125353654517818) (lf 125359358771254))) (node (node (node (lf 13221666949) (lf 1026940575230492762) (lf 13221666949) (lf 13221666949)) (node (lf 531454995955236886) (lf 792726999885283370) (lf 531454995955236886) (lf 531454995955236886)) (lf 64877763379250) (lf 85765531271196)) (node (node (lf 1812111379) (lf 1035947768177016922) (lf 1812111379) (lf 1812111379)) (lf 58829174300739) (lf 3178765) (lf 123158725492780)) (node (node (lf 2214846491) (lf 1130534358689366042) (lf 2214846491) (lf 2214846491)) (lf 9002984002601856041108) (lf 1080949681804935196) (lf 8053768244)) (node (node (lf 1450121) (lf 1130534361910591562) (lf 1450121) (lf 1450121)) (lf 55531914428452) (lf 9329115200) (lf 126457259802682))) (node (node (node (lf 1646729) (lf 131954818023530) (lf 1646729) (lf 1646729)) (lf 5570650179) (lf 2023543) (lf 1026930676673052700)) (node (node (lf 14295408787) (lf 1080990362460094566) (lf 14295408787) (lf 14295408787)) (lf 1062962225558880396) (lf 3277089) (lf 123156845740076)) (node (node (lf 10805829789) (lf 1130512369127571492) (lf 10805829789) (lf 10805829789)) (lf 51683154083866) (lf 9328607284) (lf 13422247990)) (node (node (lf 26941055131685) (lf 6272631650169745866760) (lf 26941055131685) (lf 26941055131685)) (lf 1071983720075411622) (lf 112159515033676) (lf 1080990361923141690)))) (node (node (node (node (lf 548899) (lf 119854821228608) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 93467883945996) (lf 3154468903) (lf 3154468903)) (lf 15906676941) (lf 9329000534)) (node (node (lf 7527046286980976582794) (lf 1026943874570682452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 117111478853765) (lf 2105581) (lf 1035913683316555804)) (node (node (lf 50031738724379) (lf 1130496974353940492) (lf 50031738724379) (lf 50031738724379)) (lf 16040845519) (lf 3211601) (lf 116553870213172)) (node (node (lf 29140078338083) (lf 1130525563669954602) (lf 29140078338083) (lf 29140078338083)) (lf 6376054815) (lf 116553870131211) (lf 116554004594742))) (node (node (node (lf 1409359877) (lf 112163608789068) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 8781442893991406600212) (lf 3959857203) (lf 3959857203)) (lf 62129856716849) (lf 1080989264223535204)) (node (node (lf 3288473613) (lf 15033253974) (lf 3288473613) (lf 3288473613)) (lf 927851487757353094) (lf 3187075) (lf 1026915279751790636)) (node (node (lf 17594132414484) (lf 1103478675795738646) (lf 17594132414484) (lf 17594132414484)) (lf 14698569875) (lf 85771235524636) (lf 112155958018100)) (node (node (lf 10847144912193109417990) (lf 16846274670) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7181492323) (lf 8053538827) (lf 1035953265466703926))) (node (node (node (lf 319495) (lf 125359359590500) (lf 319495) (lf 319495)) (lf 3959767066) (lf 2007251) (lf 918820090991263772)) (node (node (lf 10403094675) (lf 1080983765390327898) (lf 10403094675) (lf 10403094675)) (lf 927853687049044106) (lf 3244303) (lf 109962706485292)) (node (node (lf 6375596059) (lf 1130500274231050272) (lf 6375596059) (lf 6375596059)) (lf 1777753) (lf 109962706640940) (lf 15033253940)) (node (node (lf 58827026571307) (lf 134706147213392) (lf 58827026571307) (lf 58827026571307)) (lf 1099004218327990436) (lf 15034024071) (lf 112157300195386))) (node (node (node (lf 352267) (lf 8855392030659290234956) (lf 352267) (lf 352267)) (lf 13624713411) (lf 8121147447) (lf 1008922875233206300)) (node (node (lf 117108525670533) (lf 1103478674856214536) (lf 117108525670533) (lf 117108525670533)) (lf 1695823) (lf 3227943) (lf 1026915281094344748)) (node (node (lf 15100813469) (lf 1130496976098770982) (lf 15100813469) (lf 15100813469)) (lf 9224371956933029675162) (lf 116557561364532) (lf 112155286831158)) (node (node (lf 26391299309580) (lf 6493920523659648335884) (lf 26391299309580) (lf 26391299309580)) (lf 62129454243941) (lf 981901276328181844) (lf 131949449314362)))) (node (node (node (node (lf 1597573) (lf 125351439925312) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 7453277316283856453644) (lf 35737416622125) (lf 35737416622125)) (lf 62129856929895) (lf 123159933182042)) (node (node (lf 81605370723245044590002182) (lf 123159530373204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 125908377182341) (lf 2007261) (lf 85769960898588)) (node (node (lf 87421711769747) (lf 1130512367516958732) (lf 87421711769747) (lf 87421711769747)) (lf 12396716465226540220432) (lf 3277151) (lf 126450682822708)) (node (node (lf 55528894275589) (lf 1103490772168654896) (lf 55528894275589) (lf 55528894275589)) (lf 123160269275294) (lf 125353654517814) (lf 116555346772022))) (node (node (node (lf 2483134469) (lf 1035944475950366804) (lf 2483134469) (lf 2483134469)) (node (lf 12013813906) (lf 7453205266386399789082) (lf 12013813906) (lf 12013813906)) (lf 132507124990128) (lf 131950724382826)) (node (node (lf 3288604689) (lf 126451891093590) (lf 3288604689) (lf 3288604689)) (lf 110514207752328) (lf 3293443) (lf 981879282807078956)) (node (node (lf 121506840682645) (lf 1130494776270176282) (lf 121506840682645) (lf 121506840682645)) (lf 48384216547348) (lf 918820095219302428) (lf 1026937269984591924)) (node (node (lf 1368229) (lf 1130525565549002822) (lf 1368229) (lf 1368229)) (lf 15504007363) (lf 112159514787904) (lf 131948912394294))) (node (node (node (lf 1368199) (lf 15034024056) (lf 1368199) (lf 1368199)) (lf 4362469408) (lf 2023603) (lf 1026906483658768412)) (node (node (lf 14161240211) (lf 1080990369439416422) (lf 14161240211) (lf 14161240211)) (lf 1679437) (lf 3195157) (lf 8412634126500250615852)) (node (node (lf 14966595743) (lf 137999447359520) (lf 14966595743) (lf 14966595743)) (lf 15101272277) (lf 94567328825388) (lf 125351439925300)) (node (node (lf 90067113590792198824411146) (lf 5682227753418909384712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 61029942616103) (lf 13422878826) (lf 15033090106))) (node (node (node (lf 1400971) (lf 8486529206778466173004) (lf 1400971) (lf 1400971)) (lf 15235375299) (lf 7986798647) (lf 123155771998236)) (node (node (lf 10256777031044682629126) (lf 1103490769484300296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7449747535) (lf 3195179) (lf 13422215220)) (node (node (lf 1335331) (lf 1130514568285077542) (lf 1335331) (lf 1335331)) (lf 14832853205) (lf 15033491508) (lf 8053588022)) (node (node (lf 97318390292621) (lf 6272586616372495335436) (lf 97318390292621) (lf 97318390292621)) (lf 1621357445551800420) (lf 123159530528852) (lf 13422755904)))) (node (node (node (node (lf 1335435) (lf 1080990361923141696) (lf 1335435) (lf 1335435)) (node (lf 11216124826914795126800) (lf 7453178241490100633620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 132507192058063) (lf 119856096542810)) (node (node (lf 1695889) (lf 8855473099850629562452) (lf 1695889) (lf 1695889)) (lf 8412670172895966150788) (lf 1810621) (lf 109962705928236)) (node (node (lf 981871590655615114) (lf 134699570495500) (lf 981871590655615114) (lf 981871590655615114)) (lf 5839167571) (lf 3309929) (lf 13422477364)) (node (node (lf 125905692565667) (lf 134701986414640) (lf 125905692565667) (lf 125905692565667)) (lf 1013431976714764448) (lf 116557561364538) (lf 126450683002934))) (node (node (node (lf 13221568645) (lf 15034024022) (lf 13221568645) (lf 13221568645)) (node (lf 29140413874196) (lf 96768029491236) (lf 29140413874196) (lf 29140413874196)) (lf 974931) (lf 774704901438930972)) (node (node (lf 11879456909) (lf 1080987070501879898) (lf 11879456909) (lf 11879456909)) (lf 1663051) (lf 3227913) (lf 918844286689706028)) (node (node (lf 8117414157133615939724) (lf 1130512368456482842) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117112149942421) (lf 981870490002604060) (lf 15033090100)) (node (node (lf 1368201) (lf 134703731048522) (lf 1368201) (lf 1368201)) (lf 57731139264549) (lf 125353654517824) (lf 8053588026))) (node (node (node (lf 1188959098322862084) (lf 125357748322404) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1597507) (lf 1728691) (lf 1026906483658850332)) (node (node (lf 29139004465157) (lf 125352379498596) (lf 29139004465157) (lf 29139004465157)) (lf 43985633050636) (lf 3162395) (lf 954857684774584364)) (node (node (lf 999887088878043286) (lf 1130494776941264932) (lf 999887088878043286) (lf 999887088878043286)) (lf 1794139) (lf 1035922481624170540) (lf 126451891093556)) (node (node (lf 11544125578) (lf 6272523563778688778248) (lf 11544125578) (lf 11544125578)) (lf 61029808136231) (lf 954875280517398604) (lf 126458870415418))) (node (node (node (lf 80999653353768227677749252) (lf 1035940072535146572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 55530505150469) (lf 8121139304) (lf 1080949679992782876)) (node (node (lf 1319063) (lf 137997836746760) (lf 1319063) (lf 1319063)) (lf 6375989319) (lf 3260721) (lf 15032827956)) (node (node (lf 3422871587) (lf 134701315325990) (lf 3422871587) (lf 3422871587)) (lf 15101305037) (lf 9060565044) (lf 15034023990)) (node (node (lf 8707709976289488486564) (lf 6272613637970259607564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 61030076604459) (lf 1080980466318344199) (lf 1035944469373550656))))) (node (node (node (node (node (lf 286725) (lf 131948912230464) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 7231862344203410636812) (lf 3288719403) (lf 3288719403)) (lf 16175177957) (lf 15033090059)) (node (node (lf 6346382602072256233604) (lf 1080980466318360660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 117111747322053) (lf 2056413) (lf 123155772276764)) (node (node (lf 1269787) (lf 1130493675819008012) (lf 1269787) (lf 1269787)) (lf 16040714443) (lf 3293511) (lf 15032860724)) (node (node (lf 15235113123) (lf 1130514568553513002) (lf 15235113123) (lf 15235113123)) (lf 1826911) (lf 13422878774) (lf 13422755894))) (node (node (node (lf 7158066364012550996100) (lf 123158994157644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686353) (lf 8781370836397368541204) (lf 16174686353) (lf 16174686353)) (lf 1974385) (lf 15033491576)) (node (node (lf 1695903) (lf 1080983764853276758) (lf 1695903) (lf 1695903)) (lf 12027736550504854511622) (lf 966750) (lf 109962705944620)) (node (node (lf 18143888236557) (lf 1130514567077117972) (lf 18143888236557) (lf 18143888236557)) (lf 14698586323) (lf 3219847) (lf 131954818023476)) (node (node (lf 1368103) (lf 2056272) (lf 1368103) (lf 1368103)) (lf 1859683) (lf 126453166161978) (lf 126458870415414))) (node (node (node (lf 13221798021) (lf 1035947774485250138) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 111062083518506) (lf 32439015923739) (lf 32439015923739)) (lf 2023669) (lf 85765799706652)) (node (node (lf 5570207763) (lf 8855473103149164445786) (lf 5570207763) (lf 5570207763)) (lf 99739700883462732043010058) (lf 3195149) (lf 1035937877001551916)) (node (node (lf 2214846487) (lf 1130494776672829472) (lf 2214846487) (lf 2214846487)) (lf 9003002017000365523092) (lf 85771236081692) (lf 119854821228596)) (node (node (lf 96768164659336) (lf 134704670638160) (lf 96768164659336) (lf 96768164659336)) (lf 125909316706469) (lf 112163608944716) (lf 131954818023482))) (node (node (node (lf 1138699) (lf 13422755946) (lf 1138699) (lf 1138699)) (lf 6644392003) (lf 991351) (lf 1035937875927810076)) (node (node (lf 117108525670547) (lf 131949449314410) (lf 117108525670547) (lf 117108525670547)) (lf 1062970472097464460) (lf 3195173) (lf 94566053756972)) (node (node (lf 123705863954589) (lf 1130514568150859812) (lf 123705863954589) (lf 123705863954589)) (lf 50033282596890) (lf 13422878772) (lf 131948912001078)) (node (node (lf 26941055131661) (lf 6493992579054663139336) (lf 26941055131661) (lf 26941055131661)) (lf 1108012517094375590) (lf 1080976070084001868) (lf 126451891093562)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125359358771264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 7453250294686092181516) (lf 7449468971) (lf 7449468971)) (lf 15906676909) (lf 131950724382806)) (node (node (lf 7527046286980775231620) (lf 1035951073825439828) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 125907571875973) (lf 2105565) (lf 8855473069064303984668)) (node (node (lf 50031738740763) (lf 1103478675124649996) (lf 50031738740763) (lf 50031738740763)) (lf 1071978770998051014) (lf 3244369) (lf 5771886644)) (node (node (lf 55528894275619) (lf 134701583761450) (lf 55528894275619) (lf 55528894275619)) (lf 12913148743045081579550) (lf 116557561364534) (lf 123159530078262))) (node (node (node (lf 2483101701) (lf 116561655021652) (lf 2483101701) (lf 2483101701)) (node (lf 3557187603) (lf 7969876226739257507860) (lf 3557187603) (lf 3557187603)) (lf 62129454063665) (lf 125352379449351)) (node (node (lf 2214731785) (lf 131956428636246) (lf 2214731785) (lf 2214731785)) (lf 1035941177349128326) (lf 3195139) (lf 94566053494828)) (node (node (lf 17594132365324) (lf 16845553686) (lf 17594132365324) (lf 17594132365324)) (lf 48933972369429) (lf 85771235541020) (lf 112158239719476)) (node (node (lf 15503515811) (lf 1130514570432561222) (lf 15503515811) (lf 15503515811)) (lf 15504023779) (lf 9329115194) (lf 125351439925302))) (node (node (node (lf 581639) (lf 126458871218278) (lf 581639) (lf 581639)) (lf 32438948806682) (lf 2056439) (lf 954848888547098652)) (node (node (lf 10403111059) (lf 1035953273654001764) (lf 10403111059) (lf 10403111059)) (lf 981897982156300426) (lf 3260687) (lf 7822338316140471222316)) (node (node (lf 6375596055) (lf 16845635616) (lf 6375596055) (lf 6375596055)) (lf 66526426882133) (lf 918828891043889196) (lf 131956428636212)) (node (node (lf 58826892337187) (lf 138004682096720) (lf 58826892337187) (lf 58826892337187)) (lf 9003074083391570215076) (lf 125357748478052) (lf 112158239719482))) (node (node (node (lf 614411) (lf 1080976068271849548) (lf 614411) (lf 614411)) (lf 14161584323) (lf 974951) (lf 8412670146501176623132)) (node (node (lf 954848892909928580) (lf 16442785800) (lf 954848892909928580) (lf 954848892909928580)) (lf 5436465227) (lf 3260711) (lf 1035922480349102124)) (node (node (lf 123705863938193) (lf 1130500274633703462) (lf 123705863938193) (lf 123705863938193)) (lf 9224371956933029609626) (lf 9060401204) (lf 116553870213174)) (node (node (lf 24741830492172) (lf 81373255860236) (lf 24741830492172) (lf 24741830492172)) (lf 66527500755045) (lf 123159530078215) (lf 116561655005248)))) (node (node (node (node (lf 1204359) (lf 1080989262411497536) (lf 1204359) (lf 1204359)) (node (lf 35737416605713) (lf 792710507210866700) (lf 35737416605713) (lf 35737416605713)) (lf 7584211051) (lf 1026940571136852058)) (node (node (lf 1187979) (lf 8486529211176512684116) (lf 1187979) (lf 1187979)) (lf 8412670172896167502018) (lf 2007229) (lf 1080949680529866780)) (node (node (lf 120407194837147) (lf 1130514566540247052) (lf 120407194837147) (lf 120407194837147)) (lf 12396716465226540220432) (lf 3318163) (lf 131948912050228)) (node (node (lf 10773132750418740527108) (lf 1103492971191943216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 122610177917086) (lf 131950724382774) (lf 1080980466318344246))) (node (node (node (lf 2483200005) (lf 116561655185492) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 7453223280784909303834) (lf 29140480991253) (lf 29140480991253)) (lf 1153054011731837104) (lf 9329115242)) (node (node (lf 5436219409) (lf 131948912394326) (lf 5436219409) (lf 5436219409)) (lf 972888033719779464) (lf 3318163) (lf 123156845559852)) (node (node (lf 6936696433977169445004) (lf 1130496975293464602) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 46734747664404) (lf 954848892238331932) (lf 116555346772020)) (node (node (lf 11208532105) (lf 134703462809670) (lf 11208532105) (lf 11208532105)) (lf 15504007331) (lf 116557561364544) (lf 131949449314358))) (node (node (node (lf 1630343) (lf 1035953272043389028) (lf 1630343) (lf 1630343)) (lf 532528) (lf 2056419) (lf 85769020948508)) (node (node (lf 7748434236364146507923) (lf 131956428701808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 44535388921869) (lf 3162391) (lf 8486421102795223040044)) (node (node (lf 10671579287) (lf 1130525562998865952) (lf 10671579287) (lf 10671579287)) (lf 14564368585) (lf 981879286095626284) (lf 1080989262411497524)) (node (node (lf 90068884478223274941366282) (lf 5903588682303826657288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 57731273252903) (lf 13422911594) (lf 8053768250))) (node (node (node (lf 1663115) (lf 8855464088253328293964) (lf 1663115) (lf 1663115)) (lf 1613893) (lf 2023654) (lf 1026906483659030556)) (node (node (lf 10671546515) (lf 1103492968507588616) (lf 10671546515) (lf 10671546515)) (lf 5302214727) (lf 3244331) (lf 112155286749236)) (node (node (lf 2617548835) (lf 134701315129382) (lf 2617548835) (lf 2617548835)) (lf 14832853197) (lf 15033524276) (lf 112163608428598)) (node (node (lf 103915728511141) (lf 6493947545257412608012) (lf 103915728511141) (lf 103915728511141)) (lf 1621361844068098150) (lf 1026937272601968724) (lf 112158239719488)))) (node (node (node (node (lf 1597579) (lf 126451891093568) (lf 1597579) (lf 1597579)) (node (lf 11216124835161333678096) (lf 8781343814799604269076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16108085478) (lf 125359359058020)) (node (node (lf 1302667) (lf 1035944470581657684) (lf 1302667) (lf 1302667)) (lf 8412670172896167501956) (lf 9445858999802391134396) (lf 954857684640104492)) (node (node (lf 981870491076804746) (lf 1103512759985618956) (lf 981870491076804746) (lf 981870491076804746)) (lf 6107603027) (lf 3342697) (lf 15034023988)) (node (node (lf 15369347237) (lf 1103512762401538096) (lf 15369347237) (lf 15369347237)) (lf 9445746397716005191840) (lf 9328836666) (lf 131948912230454))) (node (node (node (lf 10000375941) (lf 131954818023510) (lf 10000375941) (lf 10000375941)) (node (lf 3557064724) (lf 792723701350400036) (lf 3557064724) (lf 3557064724)) (lf 974899) (lf 774704902110019612)) (node (node (lf 11879587985) (lf 123159933026394) (lf 11879587985) (lf 11879587985)) (lf 50032947060803) (lf 3260681) (lf 954873083708735532)) (node (node (lf 8117414155484147122316) (lf 1130514567479771162) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119311307415701) (lf 1026906486276390940) (lf 125351037157428)) (node (node (lf 1450149) (lf 138002265931850) (lf 1450149) (lf 1450149)) (lf 57731139018789) (lf 126453166161984) (lf 116561655005242))) (node (node (node (lf 1188959098322862084) (lf 126457259835494) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 5033730115) (lf 9224480056518695862450) (lf 85769960554524)) (node (node (lf 46732801187861) (lf 1080989262948466788) (lf 46732801187861) (lf 46732801187861)) (lf 112713566560397) (lf 3195163) (lf 1008922876306948140)) (node (node (lf 1318945) (lf 1103475378200330276) (lf 1318945) (lf 1318945)) (lf 52232909840411) (lf 94567328989228) (lf 131948912394292)) (node (node (lf 94569476931722) (lf 6493884492663606050824) (lf 94569476931722) (lf 94569476931722)) (lf 131407143297191) (lf 112159514869836) (lf 15033368634))) (node (node (node (lf 81000833945388945089052676) (lf 1080976068808933452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 117111478853827) (lf 8121139288) (lf 85769960734748)) (node (node (lf 1319061) (lf 1103500665089097736) (lf 1319061) (lf 1319061)) (lf 7449731143) (lf 3350935) (lf 125351036895284)) (node (node (lf 11476967587) (lf 1103478677137915946) (lf 11476967587) (lf 11476967587)) (lf 15101304989) (lf 9329000500) (lf 125357748158518)) (node (node (lf 8707655931444491223180) (lf 6493974566855176880140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 60480320979018) (lf 1080980466318344203) (lf 1080980466318344256))))) (node (node (node (node (node (lf 548869) (lf 8053768256) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 7453223273088327909388) (lf 3288719399) (lf 3288719399)) (lf 16175177933) (lf 15033524310)) (node (node (lf 7526974222789667537028) (lf 116556286312532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 125907840344261) (lf 2056381) (lf 8486529180390187106332)) (node (node (lf 32437539397651) (lf 1130494775330652172) (lf 32437539397651) (lf 32437539397651)) (lf 14966972615) (lf 3195211) (lf 8053538868)) (node (node (lf 8338730055520019054755) (lf 134701583564842) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6376087639) (lf 13422911542) (lf 954875276826345526))) (node (node (node (lf 1089541) (lf 1026932878649098316) (lf 1089541) (lf 1089541)) (node (lf 131953275011216) (lf 6494019607249497178132) (lf 131953275011216) (lf 131953275011216)) (lf 62129856913489) (lf 15033524344)) (node (node (lf 927828394321723526) (lf 125359358771286) (lf 927828394321723526) (lf 927828394321723526)) (lf 98531217821735768159698950) (lf 17248952545) (lf 954857684640120876)) (node (node (lf 15944730714125) (lf 134700107169812) (lf 15944730714125) (lf 15944730714125)) (lf 14295916739) (lf 94567328481287) (lf 13422755892)) (node (node (lf 10846928735012479320070) (lf 16846143582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6913040483) (lf 9329000506) (lf 15033253942))) (node (node (node (lf 73735) (lf 1080983770759037018) (lf 73735) (lf 73735)) (node (lf 3959832618) (lf 122060286967896) (lf 3959832618) (lf 3959832618)) (lf 2056437) (lf 85766202359836)) (node (node (lf 1812127763) (lf 1080983764853407834) (lf 1812127763) (lf 1812127763)) (lf 99740291233317385788735498) (lf 3162383) (lf 109962706370604)) (node (node (lf 6375612447) (lf 1130496975696117792) (lf 6375612447) (lf 6375612447)) (lf 9003002018649834291348) (lf 94567328546860) (lf 125359358771252)) (node (node (lf 1400875) (lf 138003608223824) (lf 1400875) (lf 1400875)) (lf 1099008066820260036) (lf 116561655455828) (lf 13422755898))) (node (node (node (lf 106507) (lf 131954818089072) (lf 106507) (lf 106507)) (lf 3615931174303144902723) (lf 8121147495) (lf 1080973872201596956)) (node (node (lf 14295474325) (lf 1103472077786349576) (lf 14295474325) (lf 14295474325)) (lf 8707854107422429315212) (lf 3162407) (lf 981879284820557868)) (node (node (lf 15100813471) (lf 134701180911652) (lf 15100813471) (lf 15100813471)) (lf 122610245066907) (lf 13422911540) (lf 8053538870)) (node (node (lf 24741897609229) (lf 6494019600652427411464) (lf 24741897609229) (lf 24741897609229)) (lf 1108016365720617126) (lf 112159515148364) (lf 131948912394298)))) (node (node (node (node (lf 1138821) (lf 15033368640) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 765688909446594572) (lf 7449468967) (lf 7449468967)) (lf 15906480301) (lf 9060679766)) (node (node (lf 385035) (lf 123159530258516) (lf 385035) (lf 385035)) (lf 125908377247941) (lf 2105533) (lf 1035913684256079900)) (node (node (lf 85231410240267290920763402) (lf 1130500272888872972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 62127843418129) (lf 3342673) (lf 119852807749684)) (node (node (lf 29140078338053) (lf 1130534359763107882) (lf 29140078338053) (lf 29140078338053)) (lf 123160269373646) (lf 119856096297014) (lf 1026937269984591926))) (node (node (node (lf 4630585349) (lf 123159531028564) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 6272613645666841002010) (lf 3959873587) (lf 3959873587)) (lf 140753663541484) (lf 126453166194790)) (node (node (lf 3288473609) (lf 15033368662) (lf 3288473609) (lf 3288473609)) (lf 119310502125765) (lf 3227907) (lf 94566053527596)) (node (node (lf 88521223397517) (lf 137998776270870) (lf 88521223397517) (lf 88521223397517)) (lf 48933972254741) (lf 85771235622940) (lf 116554004594740)) (node (node (lf 126455045701766) (lf 134703462613062) (lf 126455045701766) (lf 126455045701766)) (lf 15369789635) (lf 13422878784) (lf 1080989262411497526))) (node (node (node (lf 1122439) (lf 15034024042) (lf 1122439) (lf 1122439)) (lf 12684992669) (lf 2023651) (lf 85767678771228)) (node (node (lf 14161207443) (lf 125359358820452) (lf 14161207443) (lf 14161207443)) (lf 981896882577490058) (lf 3293455) (lf 918828887755554860)) (node (node (lf 10805829787) (lf 1130512368859136032) (lf 10805829787) (lf 10805829787)) (lf 189121973370964) (lf 918828891312324652) (lf 15033368628)) (node (node (lf 58827831877675) (lf 1103512765488545886) (lf 58827831877675) (lf 58827831877675)) (lf 1099008066820014244) (lf 126457260073062) (lf 123159530078266))) (node (node (node (lf 1155211) (lf 981896877006602316) (lf 1155211) (lf 1155211)) (lf 15235326147) (lf 974935) (lf 8855392004271011168284)) (node (node (lf 1237015) (lf 16845438984) (lf 1237015) (lf 1237015)) (lf 5436465223) (lf 3309863) (lf 94566053920812)) (node (node (lf 15100813457) (lf 16845684774) (lf 15100813457) (lf 15100813457)) (lf 9224362949183415074970) (lf 9328836660) (lf 15032909878)) (node (node (lf 26391299260428) (lf 7453151215494289850380) (lf 26391299260428) (lf 26391299260428)) (lf 66528037642343) (lf 123159530496084) (lf 13422477376)))) (node (node (node (node (lf 1597575) (lf 125352379449408) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 6272586620770541846548) (lf 62126769446957) (lf 62126769446957)) (lf 7584211047) (lf 1035947770391609434)) (node (node (lf 1187975) (lf 8855464092651374805076) (lf 1187975) (lf 1187975)) (lf 7822338331541218279556) (lf 1941725) (lf 94561624293420)) (node (node (lf 120407060603027) (lf 134699570298892) (lf 120407060603027) (lf 120407060603027)) (lf 1513271052884099088) (lf 3178857) (lf 8053588020)) (node (node (lf 10773348923200854310916) (lf 134701986218032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 123710025179297) (lf 9328656442) (lf 15033090102))) (node (node (node (lf 9463472261) (lf 1080980472224153684) (lf 9463472261) (lf 9463472261)) (node (lf 3557179428) (lf 93469494558756) (lf 3557179428) (lf 3557179428)) (lf 140753663541424) (lf 131950724448368)) (node (node (lf 9731940489) (lf 131949449314390) (lf 9731940489) (lf 9731940489)) (lf 118760746303624) (lf 3178761) (lf 94565114052652)) (node (node (lf 8117288054694580748428) (lf 16845586458) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 48384216432660) (lf 85770967367708) (lf 1080980466318344244)) (node (node (lf 1450151) (lf 1103512763877933126) (lf 1450151) (lf 1450151)) (lf 1876069) (lf 9328836672) (lf 119852807749690))) (node (node (node (lf 1122313) (lf 125357748207716) (lf 1122313) (lf 1122313)) (lf 532512) (lf 1859795) (lf 1080949679992520732)) (node (node (lf 1220629) (lf 1035953265735155812) (lf 1220629) (lf 1220629)) (lf 43985633099844) (lf 3227927) (lf 8855355984270085161004)) (node (node (lf 14966579355) (lf 134700912672800) (lf 14966579355) (lf 14966579355)) (lf 15101272265) (lf 123156846174252) (lf 125352379449396)) (node (node (lf 90068884532267569981440010) (lf 6051162634893771505672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 61029808365639) (lf 131954818244720) (lf 119853881704506))) (node (node (node (lf 1155085) (lf 1026932873280389196) (lf 1155085) (lf 1155085)) (lf 55530505150531) (lf 66528440295513) (lf 1035913683047989276)) (node (node (lf 86871553228934) (lf 1130514566271811592) (lf 86871553228934) (lf 86871553228934)) (lf 6375989323) (lf 3178801) (lf 116553870131252)) (node (node (lf 2885984291) (lf 137999850012710) (lf 2885984291) (lf 2885984291)) (lf 14832853149) (lf 125353654517812) (lf 116561655005238)) (node (node (lf 97318390243469) (lf 84671790792716) (lf 97318390243469) (lf 97318390243469)) (lf 61030076801099) (lf 1035944471856726100) (lf 123159530078272)))) (node (node (node (node (lf 1335443) (lf 131948912394304) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 6272613642368306118676) (lf 11879686289) (lf 11879686289)) (lf 131957436235982) (lf 126458870685798)) (node (node (lf 1695883) (lf 1080980466318524500) (lf 1695883) (lf 1695883)) (lf 1630279) (lf 7986864223) (lf 123156845461548)) (node (node (lf 981871590588432522) (lf 1103478675661520916) (lf 981871590588432522) (lf 981871590588432522)) (lf 5704933443) (lf 3285391) (lf 125357748158516)) (node (node (lf 15369281669) (lf 16845930564) (lf 15369281669) (lf 15369281669)) (lf 1153045214564941984) (lf 119856096297018) (lf 1026940568519524406))) (node (node (node (lf 11074117765) (lf 13422755926) (lf 11074117765) (lf 11074117765)) (node (lf 64874877435942) (lf 96768432144426) (lf 64874877435942) (lf 64874877435942)) (lf 811059) (lf 7822194192156302082076)) (node (node (lf 1204243) (lf 8486529214475047567450) (lf 1204243) (lf 1204243)) (lf 58829040083011) (lf 3293449) (lf 109962706206764)) (node (node (lf 8117414157133615890572) (lf 1130525562596212762) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9003002018649834406084) (lf 1035913685531148316) (lf 7114244148)) (node (node (lf 11879620745) (lf 1130525565817438282) (lf 11879620745) (lf 11879620745)) (lf 57181383442500) (lf 9329000512) (lf 15034023994))) (node (node (node (lf 145136138895364) (lf 1080990367828803686) (lf 145136138895364) (lf 145136138895364)) (lf 5033746499) (lf 2007269) (lf 109961632464924)) (node (node (lf 10182836931262867980292) (lf 1080990361923174502) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1062970472097464516) (lf 3178785) (lf 8855392013067104190508)) (node (node (lf 1297054836638056464) (lf 1103478676735262756) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 50033349713947) (lf 1080958477897957420) (lf 8053932084)) (node (node (lf 11476942986) (lf 8781280757807751200776) (lf 11476942986) (lf 11476942986)) (lf 1108016365720846534) (lf 981896878281670732) (lf 125352379449402))) (node (node (node (lf 81000834017446539126980612) (lf 123159530094676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 125907571876035) (lf 2056411) (lf 981870488727535644)) (node (node (lf 1319049) (lf 134699302060040) (lf 1319049) (lf 1319049)) (lf 7449862223) (lf 3162439) (lf 131948911968308)) (node (node (lf 12013838499) (lf 1130500274902138922) (lf 12013838499) (lf 12013838499)) (lf 14832804045) (lf 131950724382772) (lf 126457259802678)) (node (node (lf 8707709976289488486540) (lf 87970325725196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 60480320978986) (lf 1080980468130512980) (lf 116556286296128))))) (node (node (node (node (node (lf 548883) (lf 119853881704512) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 738667311682322444) (lf 7449485359) (lf 7449485359)) (lf 16175177901) (lf 125353654517846)) (node (node (lf 7527046280383705464964) (lf 981901275053113428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 125908377215173) (lf 2105589) (lf 1026906485001322524)) (node (node (lf 50029725442067) (lf 1103475376589717516) (lf 50029725442067) (lf 50029725442067)) (lf 16040714439) (lf 3178833) (lf 13422297140)) (node (node (lf 1351717) (lf 138000118448170) (lf 1351717) (lf 1351717)) (lf 6376054863) (lf 116553870131207) (lf 1026932871938015286))) (node (node (node (lf 872488965) (lf 1035940077903855692) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 7453277320681902964756) (lf 3691421747) (lf 3691421747)) (lf 62129856913457) (lf 125353654567012)) (node (node (lf 1140957193) (lf 126458870415446) (lf 1140957193) (lf 1140957193)) (lf 127007486189767) (lf 3162371) (lf 123156845477932)) (node (node (lf 18143888187405) (lf 1130494776001740822) (lf 18143888187405) (lf 18143888187405)) (lf 14295916691) (lf 774704907143184412) (lf 954875276826345524)) (node (node (lf 10847144907794593103878) (lf 2056296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7181475939) (lf 131950724382778) (lf 131956428636214))) (node (node (node (lf 188423) (lf 119860190183514) (lf 188423) (lf 188423)) (lf 3959832602) (lf 2007267) (lf 109961632202780)) (node (node (lf 10134659219) (lf 119854821359706) (lf 10134659219) (lf 10134659219)) (lf 120410416455883) (lf 3211535) (lf 1080973873275338796)) (node (node (lf 2080595991) (lf 1103478676466827296) (lf 2080595991) (lf 2080595991)) (lf 52232641372183) (lf 94567328645164) (lf 126458870415412)) (node (node (lf 32438747504683) (lf 16442523728) (lf 32438747504683) (lf 32438747504683)) (lf 1099008066820260004) (lf 119860190339162) (lf 1035940071326974010))) (node (node (node (lf 221195) (lf 1008922878454431820) (lf 221195) (lf 221195)) (lf 13356277955) (lf 8121147479) (lf 109961632743452)) (node (node (lf 14295408773) (lf 1130496974085505032) (lf 14295408773) (lf 14295408773)) (lf 1062970472097415308) (lf 3211559) (lf 123156846018604)) (node (node (lf 10805813393) (lf 134701181108260) (lf 10805813393) (lf 10805813393)) (lf 9224371956933029675210) (lf 112159514787892) (lf 13422297142)) (node (node (lf 26941055082509) (lf 6272559594774731063308) (lf 26941055082509) (lf 26941055082509)) (lf 9076870067985174806694) (lf 116557292945492) (lf 8053932090)))) (node (node (node (node (lf 1204357) (lf 1035953265466703936) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 96766418878476) (lf 1450033) (lf 1450033)) (lf 1957999) (lf 9329115222)) (node (node (lf 647215) (lf 1080987070099226708) (lf 647215) (lf 647215)) (lf 125907840311429) (lf 2007277) (lf 1080949679992946716)) (node (node (lf 85232590957989897410068490) (lf 16845471756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1513254010252525584) (lf 3277145) (lf 125351036977204)) (node (node (lf 55528894341157) (lf 16845766704) (lf 55528894341157) (lf 55528894341157)) (lf 123160269373598) (lf 15033491510) (lf 1035944469373550646))) (node (node (node (lf 1409392645) (lf 1026937276695609428) (lf 1409392645) (lf 1409392645)) (node (lf 3959840787) (lf 87971265249306) (lf 3959840787) (lf 3959840787)) (lf 1153054011731837104) (lf 1080990363735162982)) (node (node (lf 5435957257) (lf 125352379449430) (lf 5435957257) (lf 5435957257)) (lf 118760746303684) (lf 3252619) (lf 954857684640202796)) (node (node (lf 86322065875085) (lf 1130491477735243802) (lf 86322065875085) (lf 86322065875085)) (lf 48384216547396) (lf 109961632899100) (lf 123159530078260)) (node (node (lf 11879637157) (lf 138001997496390) (lf 11879637157) (lf 11879637157)) (lf 15369789603) (lf 13422911552) (lf 125352379449398))) (node (node (node (lf 1237127) (lf 131956429357168) (lf 1237127) (lf 1237127)) (lf 12684984476) (lf 2023635) (lf 123155771736092)) (node (node (lf 12013756563) (lf 1080989269927788644) (lf 12013756563) (lf 12013756563)) (lf 981897982089117834) (lf 3178773) (lf 1008918478260371500)) (node (node (lf 10805829783) (lf 1130514567882424352) (lf 10805829783) (lf 10805829783)) (lf 123709622493385) (lf 954857688331354156) (lf 1035953265466703924)) (node (node (lf 58827831894059) (lf 134706147213416) (lf 58827831894059) (lf 58827831894059)) (lf 1892455) (lf 126457260105830) (lf 116556286296122))) (node (node (node (lf 1269899) (lf 1026943874033811532) (lf 1269899) (lf 1269899)) (lf 13624729795) (lf 974903) (lf 954848890963263516)) (node (node (lf 10256632915856606773254) (lf 1103489669972656136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6376005711) (lf 3162411) (lf 1080958476622889004)) (node (node (lf 1008894837821505680) (lf 1130512369261789222) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15101305051) (lf 119856096297012) (lf 125351036977206)) (node (node (lf 97318390292645) (lf 8781316788803793485836) (lf 97318390292645) (lf 97318390292645)) (lf 66528037642341) (lf 123159530078219) (lf 126457259802688)))) (node (node (node (node (lf 1204363) (lf 126450951569472) (lf 1204363) (lf 1204363)) (node (lf 62126769446929) (lf 84672327663636) (lf 62126769446929) (lf 62126769446929)) (lf 7449960551) (lf 1080983766665396314)) (node (node (lf 1302673) (lf 1026937271326900308) (lf 1302673) (lf 1302673)) (lf 8412634141899923931268) (lf 1941693) (lf 94562295382060)) (node (node (lf 711654513434574986) (lf 137998105182220) (lf 711654513434574986) (lf 711654513434574986)) (lf 1728595) (lf 3211625) (lf 116561655005236)) (node (node (lf 15369281699) (lf 138000521101360) (lf 15369281699) (lf 15369281699)) (lf 1153045214564942040) (lf 13422911546) (lf 125351037157430))) (node (node (node (lf 10000343173) (lf 116561655300180) (lf 10000343173) (lf 10000343173)) (node (lf 3557179412) (lf 765702103586127908) (lf 3557179412) (lf 3557179412)) (lf 140753663525040) (lf 774704901304713244)) (node (node (lf 10805715085) (lf 1026943874973335642) (lf 10805715085) (lf 10805715085)) (lf 118760746287240) (lf 3211529) (lf 94566053576748)) (node (node (lf 8117414157133615939732) (lf 1130511268944838682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 119311307530437) (lf 85771235803164) (lf 116556286296116)) (node (node (lf 11879637129) (lf 1130534361642156102) (lf 11879637129) (lf 11879637129)) (lf 57731139264581) (lf 119856096297024) (lf 7114063930))) (node (node (node (lf 1188959098322862084) (lf 1080989268317175908) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4362469408) (lf 1859763) (lf 85769960505372)) (node (node (lf 29139004465171) (lf 1035953266674679908) (lf 29139004465171) (lf 29139004465171)) (lf 42336164282380) (lf 3277079) (lf 918828890037256236)) (node (node (lf 14966579351) (lf 1130534359092019232) (lf 14966579351) (lf 14966579351)) (lf 123159866671304) (lf 1026915282369413164) (lf 1080990361923141684)) (node (node (lf 94569476931722) (lf 6124949611188743929864) (lf 94569476931722) (lf 94569476931722)) (lf 65428391780423) (lf 13422878840) (lf 119854821228602))) (node (node (node (lf 42334217805837) (lf 8855473095452583051340) (lf 42334217805837) (lf 42334217805837)) (lf 55531042086981) (lf 66528373178456) (lf 85769021210652)) (node (node (lf 1237141) (lf 134699301863432) (lf 1237141) (lf 1237141)) (lf 7449731147) (lf 3244337) (lf 5771804724)) (node (node (lf 2886000675) (lf 1130525563401519142) (lf 2886000675) (lf 2886000675)) (lf 15101305045) (lf 126453166161972) (lf 13422477366)) (node (node (lf 6936768500368374268044) (lf 7453178237092054122508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 61030076801067) (lf 116557561544788) (lf 1026937269984591936)))) (node (node (node (node (lf 1597587) (lf 8053932096) (lf 1597587) (lf 1597587)) (node (lf 16174686381) (lf 87970862596116) (lf 16174686381) (lf 16174686381)) (lf 16108085454) (lf 15033524330)) (node (node (lf 1302663) (lf 1080980466855444564) (lf 1302663) (lf 1302663)) (lf 12027664488512300269574) (lf 7919747166) (lf 94566053478444)) (node (node (lf 1286173) (lf 16845537300) (lf 1286173) (lf 1286173)) (lf 6107619411) (lf 3252619) (lf 126457259802676)) (node (node (lf 125905692565637) (lf 16845946950) (lf 125905692565637) (lf 125905692565637)) (lf 1153045214564909216) (lf 15033524282) (lf 119854821228598))) (node (node (node (lf 13221601413) (lf 123159933681754) (lf 13221601413) (lf 13221601413)) (node (lf 64874877435926) (lf 7453277332776530870314) (lf 64874877435926) (lf 64874877435926)) (lf 679987) (lf 1008900885000323100)) (node (node (lf 1543675923) (lf 1026940569861783642) (lf 1543675923) (lf 1543675923)) (lf 58829979623499) (lf 3326217) (lf 981894681473007660)) (node (node (lf 1302559) (lf 134700510019610) (lf 1302559) (lf 1302559)) (lf 9003002018649834406036) (lf 85771235967004) (lf 131948912230452)) (node (node (lf 1351817) (lf 134703731245130) (lf 1351817) (lf 1351817)) (lf 57181383442468) (lf 131950724382784) (lf 125357748158522))) (node (node (node (lf 145136608681990) (lf 126457259950182) (lf 145136608681990) (lf 145136608681990)) (lf 5570617411) (lf 2007253) (lf 123158725361692)) (node (node (lf 10537312403) (lf 126451891126374) (lf 10537312403) (lf 10537312403)) (lf 990904631520952460) (lf 3244321) (lf 954857687056285740)) (node (node (lf 1297071879269629968) (lf 16845668388) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 51683154083914) (lf 94567329103916) (lf 131949449314356)) (node (node (lf 1417261) (lf 5903651732698609958920) (lf 1417261) (lf 1417261)) (lf 1108016365720846502) (lf 1035940073810214988) (lf 126450951569466))) (node (node (node (lf 95118293049477) (lf 1026937269984608340) (lf 95118293049477) (lf 95118293049477)) (lf 125907840311491) (lf 2105595) (lf 1026943870812586012)) (node (node (lf 1777825) (lf 1103512759717183496) (lf 1777825) (lf 1777825)) (lf 13893198023) (lf 3211591) (lf 4295442484)) (node (node (lf 15235063971) (lf 16845717546) (lf 15235063971) (lf 15235063971)) (lf 14832803997) (lf 8053489675) (lf 13422641206)) (node (node (lf 8707709974640019669132) (lf 7453205258689818394636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 60480320782378) (lf 116557561659476) (lf 15033090112))))))
set_option maxRecDepth 524288 in
private def p16476 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ac051809f01360114241847d08fe016425a8521094e002c12c82cf071a26841d0825b04ba26744cf82ad0551135e04d817102ee135a301c0ab027e047c0ae84df0a3e12e405581cf808a017a0a6c959023300ac02b408d811a25b408c814d02aa028c0c089890c0621c40e74603890611fc034806b157e0d1c1ce8602839f06044bf8ad5039d2a660228a9c9503080c4c741cf93120464081800f029a055409f80a3008a120c23f8a811532024410581cf135210841ed839d133e0d1c3e84a99808a1342540c14d14ff02ac4a8c0af12a126260aa89a492df0f6c210412d808a04b24a7c47d12dd21c617e82ef05f229fc21083db135d207623f8481086d205e051809f013611f44d08875059e267c0108259068e2a640d644d387f225fa0e3caad131104be17e8a7e82372a8c0d440bf929e21d44a6408d8232053404d804508fa2b544a580ab00ae12d425b85210a46131426984c3017e02341028209131e25fc0e381ef03ba077c487801d00f2047c08d40bf829a252c0558155134a04fc022847d025e247c05f80f1068e267c43a89a100d60bd4048412f829a252c0558155134a04fc022812f121e019404881f185ea0bbc17c824883b705ec0ed41ef80da07c40ec40dd80520114055812100b22b3c06e418180e206020edc07103de076a408c8bd057e21c20fac06903a100f603680b903ea00f2277c513096113465408058888b24d408cca85125500be1148236801f11f4007844509a224d4542898f1256011c017894b0162050c27780a302aa269408c897f03ba0604010896d059e08144d0806b05ea2a0c21187b7883e1eda08cc0b100d2080c08c89a9083e108421183cf15062ad417c896d07b6267a08cc2fd023113be542892b005e252c0a18047131e134423e811d003a007c0ee897f09de26a408c82e905ee1ad616789a08233080c03480b1023113be495848308fe13ac1848307134a0e744cf8347115113ae23f8481158d046635a8a82805f13444c7847d029a047408c8a93003a032408f890f123e0194054802f00f2130429084ef03ba13aa3dbc9a90d6b10a44d144eb921e01944c7897f0406074c0bb817512da06c44af44d783ba25fa268c485090201c403681fd0ab51116007820f134e094c2298445037612041e381b508961ad4408821f103a0fa440b83df07c60c1c20f400f89a2003c10782530f6d1346007898f0f6e11fc2408215086e1f92267c1b1036a257c0f0898e84932aec4d0422f93420bdc4d441c780de07620d9c17103b504b6016805a81df0fac23c400f848e0924117822d0452071c26881df126a23b456b890f150a24ac05a8aaf025a252c0a1812f123e011c07784d309ae148428e84cf09d6003c0d2803312da06cc4af4ad783ca078c4af81bd131d134649a8ad712960534549890f014e134256bc0ab09a12a160a98a8489a32b5402281df00ae12d425b85210a46139426881a512da003c48781e503c6257c0d7898e801f01bc23e812f123e037408f81190236025c0078082825f01bc23e812e95ab01bc23e80270052243c48f812f819204bc08d4ad385f20bd41778abb12752b461168246959f134429184b6959b08a41234acb92660fe449d4ac988fe12041848ac7886e107a562c45308960f8c210496f85f20bd44b74ac3816a2aba01dc097013600ea560c22904692afe23e898310ea260255ec51f09712ae60248ab892df25c443a896e957711f443a89ae9033205c20a881891bb109c1e888dc957300a402b4ab78a46130a541ca83043100f601e8082956b01a402481771556074c273852309e12a8e55184e8956701245554ab1860a2a92557c06d006a020a550c4130fbd23e623e88c30fc2042434548e785ee0bec4d544af91f2081c23e8a9f126626044c388e705f610a446187e1021612a604884c5099212a425784b50a022a8402d4aad82e20772555c177034d2aa600e81dc92932a4c4a44aa787f209741ad82c4950b01bc5424aa588fa0e4a4d8c8751361206640e841710312a8e28f84c8954300141504a9f80ce01a449948f9816602b447c4a9d80ae2a6e0488a81950212d20c0c18103b92a661e782a4951b2a342724a93825a2a5a27ec52109c9136629084fc821b043454984d8952f11f40378118952b02442628a93895213740ae4a91895e12e402f40018002015a547c4d70a3a13aa546c52109692a2e03881d8896712cc2764a89874e0fea543c4ed012212cc2664a8588fa2a120d2c17703492a16065811c9507024427a8a818a42131201dc03b010529fe23e82f905ea29f64db8875138129ee23584a094f311f453bc06f023929d6182839294e7118c23c4a7188c61282537c46f094129b622f828306fa0cf2535c463094529a6107825294cf11b42514a6582ce039409b4a6381da0402530c46f0945297e03082b494bb11741e284950679296e237823c94b30c641974877801e007c14a487580e60bfc13782ce90e721cc43a83e907de21e243ac87b07d621da439c87510e60fb44384a5789ca148427a417f80a60aa2050c09d0142008a0bec17d02fe116a52ac42d061202921c7c37905cd0e361c780a307190d7e15f835e83af06040eb43ff857e0ffa529c2bf06c5223e447834b11552946234847a949f0c941938022949b11ec21d823494970d4c3914a49845a0912523c1810359) (q (ReplayFast.packedGroup 6 0x24e443a896f09d100ee12d802d08fa00ec01e8875045d00f64db82a505e22aea01dc2f904b6028c012802d007a00ec0468181153e04fc022847d0122131426385210a4612d428289a9133e21d44d0808f058903b6022808f800a016a01dc02d00760544096403b805a0094051847d007a00ec047887512de08ba047c02d133d00f6154820b133e25bc4d4403b811a00940c08a9f027e0114048803b098a148426e813f02ba252a01dc10901da023c0af803b0436255a01dc025030200b40e3808f0212047c124808d153e0114090812303aa0bc417b8abb1246244c01e803b12c6077c015817503a213cc28f84b900b107560a782eb1395071e55f82f71319057e0168249011a00940c08a9f014601144b7898102be2a4427940ed804a060412d825104b604240168249011a00940c08a9f027e011423e8091098a131c2908523096a13c417c815f10ea04244d480ed011a00940c08a9f008a071c0ea415f823e253409081231242244401e803b02be258217cc025055306044bf425b805a0094051815992de267a0a7c47d14f904b623e899f134a21d4082c35b134100b6046802503022a7c09f804509520bec0168941126613dc1058090805b12a4012818108fa0564082802d0faa25fc4d4812d01db0fe44d0402d82b20414076813f0552053c12d802d1255053e0ac814e8553056408382a882b303b42548025030211f40ad84df12fe26a4096892b068e26841fc835b1141041608282fb095202340128181153e04fc0228159012209464bf820b1351056609f84c50a4213740a7815d04b5053e076808d02b103b617d84a9011a00940c08a9f027e0114076825112fe26a41058091098e148c282812d154e2682096c08d004a060454f82fb027e011425489a912fe082c04880a3013611f4167812d04d22672082c4a9011a00940c08a9f008a11f408481050552056c0a784df125625fc4d48347041622841fc82f88553047c17d84a9049202340128181153e04fc022897f1352252c10581210246024448f890f098e00f401d852312be077c25584f1055113de254808d0146026c23e84e9059e04b4134893682bf05d40af44e9804a0604046800f15962502162c3f9058904b62628521096a04b217dc4a905f60bb44e544a989520bb44d144df84b62692267c5210a0e0c52254c0a3083e108c21083cf008a028c04d847d13460c54285851f0a020a8412c825d0d690926124898e894f0114254421b85ee11f410d82fd05f60544269449d893a090c22042f9827e07c404884c90a3e140440b42a9804a06044bf808d153e028c04d804508fa00ac0ba800b03a609641fc86b48493207412480a30f6d092601282490302133c4bf4249804a0604051881d083e02fc4d482a905e20bdc17d8248855302340128181153e04fc0228a82854b239c4db82f31381094612889a4838f000c02d40bf950225fa012c025029e02fc4a180ab011a24c403384df027e01141528977129e024426285210a0e028c154841f08460c544ba40bf89be028c1548421079e00940a782a5011a011405f893d12a6019c05581c70146108423e845308960f8c4e2887505d626f20e3c13f0122132428f84e90136133455581c6817f137c05182a908420f3c012814f011a04fc04d804508fa02fc49780ab15a60be40ee802102e20b3c266806b12750be654f893302ee133205fc4df01460aa421083cf004a053c09f804508fa019c27b84a712a2133417a82f9017d129e04d817102ee129a27bc06709be028c1548421079e04fc04d804508fa114c22580ab07c60a7443a84f702e2000c0bb81dd157e0bd454e44f7899a0bbc17a89ba89bf028c154841f013625b4102820912fe263c10f81d885530aa426bc9a9041a25b2154c9a9054a0aa44d244d3936226f2154c4d30552137c4b684d705fa04fc0228067099a0f641e780a3013e026c4cf897f03ba008415544df811a24d2154c08d126a134c04d847d01460bf409f804500ce024426385230a0a0aa416582d1098a1484283830f13450aa603382fd08fa26841ad83f90faa0b14121849d0551134e012814f14fd133654381a6804b009449542a984c2098c22042a5804a09460ab892a843711f417b82fb017d00960468935004a25b426b825b134a0944022821b13520a944c780ad09bd0a96051841f0842026c23e845308960f8c43a89a106b61ed4403821f03b21ac40e6897e8437023449a806709ae04fc022847d041a0bf410d898f0552069c2768513099a140c04882a5014e2684487835b03de134c403421b841a01140568091098a1324290851f09ea13a410d81a7084610441e7881889bf08140518421083e0f3c21181a714ae086a253c1dd12890946012808d04b6094449a425b82a2252a128c025134a25b4051809b04b6135c02284a7034e13b42898503054a268417a8250854b028c04d847d10ea0b3c4cf8259068e0be415244a781460f3c21089a905530f444d3425180ce04fc02284cd012202b4128425b840a0824106898f12fe26a40ec821f083d057e0ef81d0823312e428f84df02bd04360228118812f2af427b402d818a019c08640258156023409f8097013601144b6893500ce180c26b89a304b60094013802b005a243c4af899d010a00f416d898f134208141758a9b00bd096e0468935018a019c0ad80ed02b2) (ReplayFast.packedGroup 6 0x11f40098935088a26a4037811d15aa007c010806904160fe44d082cf05d20c0401689a502962a72009c001004a1214241847d005a24d40378a97023a004c06481050002111449a8ad5008a0ba41818309060e26844d2899f04ba0162082c0a5017202ec09e4059868e016414f805789b212d2010c001004a11f449a897f00de2aa408e4001805a000200ac3931349000600089a2800b011402b400180020bb417882eb021e071c0a74001800a11fc24080210866000400a81050292041c012847d0232008426b8105000a11fc2408433000200540338045135225b408d8429025e01c41e78a83099a077c0d94107820a001423f8481004210cc0008015020e05260c0811b88fa26a44cf897f085221d40a44107820a001423f8481004210cc000801502360c14083847d002a0004010800508fe12042198105023621d426b809d00ce01144d489a10852231454183f903be05360ec897e8237114c22589b707ce04ba082c005131d0086002847f090210dc000841f060e267a000c021004a11f408c8105023606041288015000a11fc24084330002263a08dc00508fe12040828433053a0054229844b023504be214803a820b00142758021800a005423e847f090200840c081050866263c0978107135225fc1808429029326841fc88c4825f005400280210302041423f84810866263c128800180ce011423e8091098a131c26485210a46147c25a84db0a0225fc0008243135210a446283f7082e023c151846d04be1102000c01500ce011400041058612041c181800500ce011423f8481025e2a04082412f8552008614e8005002a114c225847f09020084219811b87ce26a401d8429131d00ee23e88c5082e230a010c309020e02740028067008a00844bf81dd02f625b44c7895f040a00ea082c091020a0f3c21b841a80430c0c0028067008a2a04010809082330e4c083410b868e03c2083c1491349008626281050a420f3c2838020800b06d400241058992147c280810481db046c048405b84120692002c9a3000a016c174814c80b725b4002802508fa0e4c00a8067060a0c24180899f135226841ec825d025a042c27f80078a461412002c01500ce011423e8107000a043c4d2896d133e052402988751342001c26b89a90122131426385210a4612d428280ed0215001e012841f0842001c1e7897f0412016a087c47d05de0bac26940018002043a02dc0450122131429084b500b6000c266400780e2076411080a4800b041c00a8067008a11f404e82e9134a267c0a48875060e268426b89a90122131426385210a46130426d850502160014003826104c6043c08c849d12fd04660f781d9121e077c169807c82170b14161897f05a607bc4874107802a019c022847d08a6112c14e82ed020e2b1426b83e7134a25b44d481490215041e176829d002a019c022847d08a6112c4d2896d0292041c4d484d707ce042e1ec80911182131420984ce820f0bb400a8067008a0c0c4d0825d020e04b41e989a6820f13fc28085230a3e141426482c301220b4c104815e8043106c2118314802b00b400a847d004a0e4c00a8305133e00844d1405588520c52010c015060226840108015061226a402a830508fe12041fc81070fbe105421687e4820f114c22583dc8043005418089a105d2019c00a830913520154105804502160244264851f0a02090c1ae80210259041609689a080ab0aa400a830908fe1204082843313520c14174810308a6112c1f38055020e042c08c83d9025e25aa08ccaa10fc1041e0838207041a25aa02ac04500aa25f44b483d9095d04161548015061226a4180830508a6112c1f38105134204640afc171121d0466241848100ea0b4c17187c9082e1f1a082c2e900ce042c084815f023204140b8c1ef12fd041600a830913520c041748909020a24120afc015061226a418082e9130625c4082c20d0209046601382d300f6130c2918509061d017e08c805e829b0094552410780ce0114048810700e2131429084b5008a07740bd814c820f01c402283d903ba05c4266410580e2019c0228091002a00940ed81ef03b207740ef8171020a2ac44d584c70a4612ac26285210982019c0228961122200ac083410580ce011404884c70a4612ac262852109820744015815f12e2241412e810482bf01140af41d1898e148c25584c50a421304033804512c6240c12e8027020b041403c41c788fa0094184839282bf0f64266412f88fe12042148433082e1f9200ac0151349041e0e3807905760416083800a802b00b400a402187ae0f542204015802a04bc0338149004226a410580450122132428f8501098a14842838105134611f443a899f008a01cc23e8385053e0c3c12c82d105990086154897f002a26a408281d109ae11f403981dd00420b3416881d903be112c43a845307ce04bc0a48067008a11fc2408091098a14842608507038e057c0f780810866075447c831312ea0f644d741d58826105455081090d11074605680a7015e261c4cb81ef122d071e013807c82bf241448883d9094d04fe55e84f2825b0bac022825d0541023e02282a0811b02b4053890c802b2694240810500e611f418182cb09060b3c13482e7002a009405280b909d500f621083cf099900ee048802b09a10096012802d815e268a012c025011a028c23e802d0076))) (q (q (ReplayFast.packedGroup 6 0x21e21b2c3e907de217a161c8590586214a068c0d106c910c6191811c810700fc04143f78bda0d2c30043f589ce00821f3c21504ad0f961b982e282ef01a40bb815887c30df414682a1854202f21ebc1e700c90f56201836a87a703fc09e43cd882a29ea1e3c18f047508261048ab2811b01441e34001811a00021e5c43b046d0f261d5814c878f01340e143c587ca11341f0425988c6127a0b9c40d04b103060b980c083ab0c6c19741b38366274c09289de8367049c09089d0801306cc00240038012000c0ea41a9896a13640d44097812e0862152c24d05490e9610781c281830814060418588aa11640c2439f813210821b2c36514ed0e6621884890869033606680f487170ae41fd436182120d8214bc325052d0db61d383bc86d70eac0874261829a043c021826084fb09f4145802286d30d4412d4367807e022a1aec31708810d6e23883a908810d1e039806f06ea046a17dc37905f50d1611682c8868709dc1974341881e128217dc40505f50cfe1a780be867b11a423c4315844e08da189c18f15810c460f281e1141d0c3e50081e314710bee039806d05c50b4e03882d305f6048c0928a1c85f70b4c036807113ce04844fc42f9857e0fea177c07300de0dc417742f581aa08da177c323023107f620381fc85a701b4038806f13e228b40938a1483b30bcc0ec4247845a091a167c06d00de0b4c1678a1f024a27f2169c2d3145d091e084824685d70e0c53542e9802e026c07a42d3942e049c4fa42cf8242048c4f542cd807e021a165c41714f50b260e68244817702ec0a880a4858b0fbc42e42c387da0fac42b42c1874e0f0215dc21504a50aae5138a2907f228920d9c159096d05d6101817503c206ca065c153019603d2154c07705b10a961c08081027903261d283be8123032404842a388261282150c455021d0a7e1918a6c853711842504293864602fa136c18f03d509ae21e83c084c7100c21b40118526004414d426184d20a5212dc371064604ba12cc08105cd094614380fc849702ec1cb815114a9092625283a084870e0c24f422f88aa0534087804304d60a52110c34b0661086e03082b6841b118c23d41fb866210e423d41f7875e0eb401141f18646045a0b5c46708f5058e0b58163014907be072812e83bf08a412541dd874e10020edc3730231021601f808483b309740ea41d7815a00120eac04b00ae00120e9c35503a30e7c245839882fb116c0be8023075a068206ec0dd0529029e05381d0818f031c07a41d1804e00120e3c229048906fe133801480b72a3402d41b983f6125c0fb413f827e001206ec26d04d6116a02fc22704690116022805e81830124266406b80d60b12047c0c101b901f6176808e80bb011402e406580ca01f20d9c06903a5012e02582a080f3019403c41a980960a7a078c0490351011e02380f082bf147c0af41ad89f6146a0d3c4fb0a19069628985188303147428741798a3a13820acc52302b105c629184e2801712c4005415f895a002a0acc4ab0015016e024805a829f0dfc532408b80da022a043c06d010d053622e83c6829701cc164414980a206b209ac07103b904ce03881d6825f117c19f411d88fa0da208dc47d06d5046623e836c822f11f41b340f5809e03d2042c06d0109020e0368082811301b4044410f88ba0f12085c45d0799041e22e83c8820b11741e540fd88be0d12076c45f068102fe22f833c817b117c1a1409180de045a046c2b9001d01ee0288a468003000447a4059894a10da01ec135093204ca016c02d024604844f6402d93fe0494510401580a60aaa009c1510725003e00a802d1342004c0dc81bf01fa2a1402c806b020611144b6894b131e269c4af8143040a02c40b9800f14f2028c0aa89a503e213341e783d1084226a2007c173040a01ac081800f017a032448f8033007a13340d382c100f500f603583d107a626a44cf8307007a268a03dc00b09de13b202cc0470092249a01dc229088100b60168001037223b2016c935007600b201ec17301660bac1028049007900ee00080fd11d900b600a89a1129600b411789a9131e02c40a0896d040a01240338453089611fc240842f07be269c01d83d111ba0d7426680ed07ea05e42378440807726a44c78453089611fc240842f07be269c213803a805b263c4a580b112da0814024800111da00b418481bf12be05cc02c8423154a026c21083cf034e139429084f50432077c0f0814c80b30c2420f402d92960504033898f0162012410289a505ea0244265851d0a220d6c207838b004b11b425040218092069a00fc3550741007618f835e802b0704009c8ed00030004012804508fa004c49a898f088a01bc542811d005a007400f80bd002a268443a82cf059a267c174830306020b4401081dd04a226a44d280690296016404840158002111449a8013005a2b54007806b002a25b40c0897f017e0fe44d4807b1532052c56489a480f70ba41798158802b01ac0008445126a11f40378025023a032448f8a97023e004c0168ad5157212dc29184c3002a050c4a589a31526243c169807a802b004c4c78001126a11f40378025023a032448f802d157212d429084c5040a01ac022809105d20bd400a4059808a131426485210a3e141c26a8059125a042c4e2405988520c42016c025015602b44a4808c802700040078025008a) (ReplayFast.packedGroup 6 0x34c08c80f3058e0e4206ec51b071a0d5c10680dc8297100c4b5814c827708ec089c3350ad1037645d8a44819f113c22880d2816b100c14788e68003100c000824d02f6139a043c0b5010d01061d68281021d003e085814d075a0a52000c40301ba016420180410792061c00083d5050208bc06e87b5001e033c4b18940819f0524462400f800201041ea8281045e037420187b5066e059c20c814b001e044c49e400f8082059c20c814b081e0f54000833b066e100c06e8281045e1ed40a483ab06fe1174462813b001e2564067829b08b5059e06e83988083037420187b500820526246843680831174201800106fe03744628149086e11fc1178a4f0082042c08780bd08ae1134071817c808300044628149045e0a044a080dd000208bc02083370676059a117c4030522239a0dec4030379037620180dd037b06ec1e441498ba20b2c2e640dd8376088c000837f0806042c0a682cd08aa039406e812f091a0d244a98403029a0ebc22a822302160b34000829105020374246895f127a083445d846b09450376072816680830e7c043400188060004020810b030e01644b44041880600040dd810a80030524201800100b100e6231846a8003052443b8403045e117401c819d0786065c0de81af052a0984118800104ce116c230837b08e60f14207816904860e7201cc223059a083c0a4840308ba05342298457089a037401c804102d200f40658101069225b20a4c96f12d6117420183c9029a114c22b844d075e037401c8149038525be28d820f12db083412987f092d7061c4b4c71b00be1de24b1c56300be160a4b0c323064e29da462c37f01ca23124afc42d061210824acca77013e008a4abc13503fd254e072816906a20e6c01e80d1025d1fb63f5834b0fd90da6072836892a30784129494f83c2071a4a6c48d0279252e201814c873f0e7c1cc417782ee28f450481e71469252603989488653045419441838722046a0a5c1830295077e0e681de929309a40114945880610b245dc7d51175250e56087d688d711b4235493d86ea24f408e814b022a0282089c38d06460e341ba811902260e44184839882f7100c0bd813492830dfc527802301c604ba1e9c16903a1059e1bf83d3025d05860b38160927b0dd408b43298652047249dc16903a524e618282b4926f0e0c0e9475787d60fbc3ab446b88d622c249ac169074124ce13b882892630d54124492f8dde063c3af492d80c224ae1aa82b691131344444492786922942491c40505060b72490c18f047608d406a843d122602f21d2c23d04a6068c1d2491f8706128a48bc103026d142615f8508922709cc1e049118826243e1d383fc81f303dc07c8136921b0a0c4604909882629ba145c28b020d24160f282d69207104c24f43018602052a287c50f06b523e620183c891eb100c085413b826e04ec05b808691db11ec21c832e91cf0674085482d844e11a411e451b905a146c428414f86fe03940a782cd027523761c2835e918b01bc036813a918709a40a548c186fe03941a980fc8a0b0afc28248a18206294a438c3e307be0c1c0bf44cb8812132a42fc41300492176204828d06d520760c388198756041a3e4c28d08121f2240bc86107de2152403c197149d1f96204810e8fc3125421647df831e0b023eac38511591f261d7810e8de3294437842a181ca0a823e3c48d08651ede06a83148f6b0ebc0cb814c87970f2c23d46b5875e06640a646b186a604ba344c20d044e0d2411b80d504b5180e18a8a5101aa0d2409741838806060a0dbc399078a06dc15a43b7876e1102135c26b046917b60c78a4c8a47049416b45218886111c1ee443f86f20e5a11cc43f0471147e20783988a3b09cc10d451b869620e228cc18f0909144e0ad82568a230d2c39c450f865608da286c34b0f2d142e207820f07310f1e0c7805e865b0f1c106832d0581142613b81dd05ae07942254507830e0f22278ca73047608dc1dd84f08a0b0ea420b83fa8a07063c22541eb80ee07aa280c07705ad13be11384ee89ff087c0fc44fb88ca11ea273c21f09cd13de13b84f581b60bda278c43f066513be0c382348247286c511812313dd0bde17b833289db09dc19a44eb81b607ea1a1c319068509be13782ff029513a6181842089cf066c0fc44e5869619c2271c3ef0e45138623684df870a128a26ec38504b1136e1f7886289af035401744d582b60952269c4a5072d13461a588a482c3058405244cf894a10b20aac27302a9131e06d802e830709c4263417b830605ea266c34b1075132e142836a8993118c23d834b0e7d1316262820c898f09a408744c586961cf2261c0db09830c6c19944b98826105c42e44b181b604aa1cec4a50739088618c8220895f104c12c417b82f60532256c34b02d512ae06d83148663036c198419f833e0412254c69301b6227a253c1870475127606d8236890b036c11d44838336042a1ebc66707de199219fc06102010c4610f8436861f0cc417bc43f046d0116057804482ef0c4418740ab81560572018c03107ad01260248176858b0fac162406b85ee01aa0b9c377067d05561c0817281930fa406440d182aa0342034c0610561019e033806903bd120618280a488030ea4200447788ce11da238c34f072d11661f783ed11a9112e13b82c0888b0ddc097401d870a007221ac89b04ee)) (q (ReplayFast.packedGroup 6 0xca404e808f090209741f785750a76048c313425d80da01bc01e809d0afa18c40918540811f0bbc036806f007a0274047857d0c6215042fe812385a600b406d83f904b9023e177806d00de00f4194809d07da023c20e853d0c5a17d42bb82d3005a0fe406d8122811f13442d282ef065201b4037803d09a2139401682d307f2023c2b0809d00da01bc2d980db04bb107c091408f865201b4037803d0756134427280930526089412e84570aca15142b38061042a01dc4fd89db13e6023c4f4445b8a9e12b42a8425d86520fb4177859704ba116c2cf8489092a007a272c2ef08ff11fc29944d1875601b4037803d09a214fc294822905260b2429344d187560b4c268822905a60bbc14984e5039a12742fb44e585de12742a744d18af60a4c0e6854489770a1c40c40d38812034a240c3290bfa0fbc2f9447f895a14da235c52d0b7a16dc2d88595039a01cc036807100de01dc50589f1057e04242d2402d80e601b4037802d08d628c409389f688e70d3c124447188d60b4c04e806d00de0fe4091823b030e23e4210446b80e601b4037802d14310dae24a8287013a006c1b58015055d034e1be828d01a5118606a845b846e08a411d85a30a0e10421e5c3cb0651115e194857d07de0fb42ba8565099615da229c3290c2e0fbc309445186ee0d3c128444d869e1112218c3290b720fbc2df4411865216841f785a687fb0ca41f585ce87ef0ca42ae83ef0aad0ca6194862487eb01cc036828501b90f0e202842c8307027404d807300de060a1c6c5690ace13b42ba432986520e342af82fb0bca18cc2d581cd0786186415f807300e2290a1e1c07300de0dbc08d860f0706299a1c6c5c1071a16aa194c6330c6a0a8c236860e83fb087c19481fc873b0ea41ce43a5875210441cec1cd07f90e362c0806d00e2094c560820f030e06e20fec06d00e207f21b6c1cd0b550cde19b835786ae27540f089da86af078c0f289e282ef01b40388176869b0274210433b8aba18c40e685a6866f27644f081e713c90ca624684970621067e2058291033d08ae11580d7046d0bce3f0839685cb121c247843685b71d5c3a783ed0ea5099e05780ad1329060621e8234815702ac0c0845f0a3620ac38c816901b619720c0c3490922121c22f83a10a3502ae0c0806101aa0d24080826712aa02ac09080cb127d05e616d82988157099c03088fd0052017425d817904ce255447e80d506920404065893f028202aa0c0c18104ce29cc456418180c20d2415b816900c2099c47e802900ba12ec0c0834d04e6099c22e82e50ce60db433b42e588ba036c39d836d0e790b862488487072d0b7e0518487091e2952166c82f07de20d2163c45d08be225c44f83e911350a56113846f00be061c1d2427188ba117c13883ed07de224a138c45d08be22541f5889884cf0d2406a845d08be099c3a088850c1e22bc30680db0cf60a540308271058e22d41f488b102c20b2e15382b4858f0184138860d0c1e058414dc487091e10b418382b4852b0d24248848708be24d428d426786921244243845f0596099c28d871901b624d432e426781aa0d242488493090e099c03082950202032c09b801f05350a5622e82cb052a0fbc268873b02d2036c339429591561cfc0b480db0cf1099e1a482cd09221174243845f091e0184163816902da05944958397056a0a5452a8267001a0bec14c42c788ba2294302804d05360fac16388a6859b0d2406a849104920a6c030827184e2032c08042cb86921174243845f091e21fc39683ef110620ac28e8437043e22043ef86d884971244243848f049502ee05d842c849701641258248858f121c247842d08320582150c491090e05b41d0429b88be19c439c80db10f90a5622f85e70a6a036c2b542938336102c0a640bb861202ea09cc495092e04e2043c35101f900d601a8086819f102c067428f8812042a05ec37f017909c62498491026d09861be80fc84bb166406d8560818b05e427c4047818a011a025c25d05e6012a121c46908ce1dda024c04907e9025e0568097000908c636b820d0d9a1b5c1a586cb0d9e0ddc35c83490a96153411886d507de0fb436886d307560a1c128810714ba039c403423180c212941248397056a05940b684808087010c0d0422386ee129423841ef88aa047408c82710601076e0e281c6835f1394334417d86e210c20bdc187038503be1bf81ee813f0dfc07286b0812b103c12c405186e2180a026c04d0c01013e14382b6809b01341a4817a809b188c233858f0ae2089c0bd83f705ea1724311809f012a014c028804f009a04040b7837f025e094422784550c3603bc1f1861c82f705ac3114167845a08f20a5c403022b0a1c1b540a986fa248a018c0a90061044620586b481e70dc414940dd85c2125416f40cf83360f2205ac10f0f6a09f2050c35108890006000838108060284252842d081e033c05a8a710bad033e20184a5085a0f5427482dc816b100c000838101420bec05a87b504fe008c20184a5086e088c216816901be0e7452a8309022203cc067842107920eac0d7887081a701b403982e4814300041c0840301420a3415040a18b92000405a84030f6a0454087845508ae0eb406e80d30046028404d8391068d045600080b508061ed413f814b08aa115c06e80d31292008c03781da81a70e0406f8329022a) (ReplayFast.packedGroup 6 0x15a4284856701ba09cc0bf8a590ad900f62f6818f046a10f41e0827312560f9200cc00d0032046c0d0805d005a00ec039806106a602a401e80f50a8a149c118822b0ab60afc0ee8a89041601bc0318109159901be039806d00de08ec50281251465018e02e811b0076156c15f83a70a4a018c1dd818b032207d427982b502be0a74190826481eb0174016803b023600f403980a9001a00640d0809b012601b400b80f50ace15ec2948077057e0b5c1dd8a0481eb0d4c030818f046a08ec21e80d5078209cc49580f4807b00ec08d806d00de039401e81690ae61554189859e8263046c2a485970ba607345248584823707f4016403b80ba1384303402d805a10c4016832900760fbc2ba82fb00c2024c006801902360fdc0d08225042a070c0d18591044e11a45288257046e0d240ad80d514c6090208dc06d00e2046c0c38a690371046e0168ac1082100ee2be802d0c5200ec2a081230bfa046c06a83150b25048e19480db09e1046e01682fb06a600ec194862900c2046c22283170c16119c2d3822915820ee4220411b8136024c00b80f582de03d201dc02d0c5201b4037803b007a05a4310403b805a0ca406a80e509e21202016c05d012601cc0368071023600ec01686310aba0afc19d8a0b0afa048c0f38225147d048e0168ac10b4d00b6194802d023600ec09181310126089409c81cd02ed04e602e82bf00e601c41ff8427147d04c62cc84ad0b35048e091805d005a17dc194813104e606cc0ea4131903215ec0c38ac10b4900ee01d85e10246132c2e9403b826217542d381310652178c02e802d0bfa0c6c265862f08ca0ea401d813a82630ca408d813107da024c1128183042a04e2098c32907da04c42ac41838b6216ec26585ae82730ca401681390bb212b42ed41398652017409d825702b60fb4016806d00de102409c8461007904e604e8073002e003403880eb027210742fa853d01b60aaa09cc3ab0272132c3f285c504e6130a09dc4570acd04e629784cb0a6104c611884cb0a91046e016832900da01c4205813103360a4c0ff83c902160e8c1268273050a048c08d85e307da177a091c3290c620fb4316411b80ba0afc1fd82d5084a15f42fe85a7098e1502016c02d009e16ba016c02d009e04c2016c02d01ca0354069805d012601cc0368071044a046c2be85e30c6215742a082bf00ee284450581e10475046e194805d07da046c2a285490ab208ec143881c8237034c10a811b047600bc0c385970976168a08dc07300da15ec2b38529057e01dc508402d80da01bc0918131023600b401e815b07ce1752016c123026200b42974131865217541f680cf0b9d00b602e812301a6046c2ea82150059048e1a9836b04a100b62e185d304ae0afc0ad802c82371524027c061009d044e2358546812b0e0c04a405d80e601b400b800d00de017406a8123023603ac09c813106ea046422a813b0652044c0bf802f0b320d2c2cd417f83f615a2089c329079615f408983ef04e6043c2ba413b801a005c0758375068e027404d801b027605fc498839082ef116c194413b801a005c075837500de01cc036813902321154194825d027603541a3838302ee113c1ee840f04b20ca209dc00d002e03ac036806f06ea01cc08c84550272035400d8273053205340c3813b069209241f2417784ba0ca4087817700c224ac1f2838d005e167a0bbc3fd0b9504c62b7805d01aa0b4a08dc05d01aa046a091c05d024605a409881830c21048e02e80d5002e0034075811b85de0b4c2b7405d80ba048c08d82ef08a60ca208dc1ef02ee056c194807300de05a4252836f02360e54037807302320c5c08d838305de07cc12785690aea15b42b3827706960cba127c00d05de006c14c824f0b6616e42da85b10a5a09dc1a580db1455093e12b820f012b02541cc41f380de01cc08c8455089211f4201814d04c6126c0f9824e83df0bbc19481ef0bfa12b430541ef86520bbc0f7845387ca05ac30243e58be20d2c30241ef82ee0ca41f682ef013a01cc037816906de107c08d811903de0e0c1ca8317089e0f9410d827308a614cc238832e88a7114c25785f688a712b419980db0ad90f9604e801b0b9e05fc1ee42fb865217541f785ca82ef01cc03683e504ba024c0068019081210341fb81a1044a05da12ec37305f6060a091c1230c2201742b7825d013a026c252835106ee0e4c1cb41238ade17a4091853901b60b4e017859c8247048c02e425d82b60ca4229861707da171c30a806109960eac2ee82930aa6013c2f4808f0a72048e0b48610811f01dc258404f86a6013a02ec05d0ade171c03085b7052a163202ec06d00de00f4194808f00ba048c294857b05a6097401641fb869615b2091c06d00de00f4194812303f614f427d847185de14cc1a5853683f70ca4177809b002e07ec2fa84fb0b8a0d2403080f581ea04020fdc32901b607ec23881b386961822091c32900da01bc01e88f9030e048c19482ef0a7e17dc275861f06920dbc124412380da01bc01e82ef09ca11c406d805f0b150176036806f007a0bbc194847f00da01bc177832905a600b409184d101b603642f983eb0b8a01840d9805d096a13f4104882d0b151346194857b04bb0fe453841238652048c1778569044215b2091c2ef0652048c18a858a824708842788606811f0bbc036806f007a)))) (q (q (ReplayFast.packedGroup 6 0x2fa18dc1870125077e08181de86230c94193802285f701841a982b6832f132439a4023833a065c011410b801a0f243da819d0045041e15080a08127041c08584550125028607080a085e70a1c46040b9850e0d4c0264085810a02e41cf42f18ffe0d2c3fa404d808200340878455075e0132175c00d00820a34132810f075e0382041c2c3080a0bac041403586ce00d415b41bf894a0d5452f821b037e0c1418382f285df0b0c20284e901050bae207838a85d3204446a42e3895a19d216fc36f09350b661a98a5e859f10641ee4149892e052201bc289056e00dc07e4113894a0d54089841905e5044e00683550226005c05242cd892e1f1a097c3b308aa0ec4070812e858712941e1407380e60e5a090c4a5001a10140bf80bb0241093e24a848b085d092610f824e82c70dec0b18248847f106415383c4845b0c7c45c4109863e0e141b04093892a02fa01fc09110a202443c18725012600fc25287c5045a04241a883770fe21e0c237823e8213199c24e8836812702443e2878310b21c94116805f046e0b0c06a8ad10206046a048c093007e024416682cf0f7a11a432f891f15a2040c084817d107d0b3e166846914a20d2448f837709a50b363b38779041a0d2423182c7894a0ddc11fc25502b608fa155c351094a0ddc1cd4091807e0834048851b0fda0d2414f4121894a048214fc25502b612941298a6b041e0e0c537839b081e1254217412186f20e82049c093053e04842348a510692039412d84a3107e0e1441c429f8126048428d8a5084b3101c12684fe824300fc0908092848f0e0c530423f923e0e6a090c37b094a29441a4816905d60e6a049c03f0ef2024425281fc81231dd42568776807f096401f87830f8a024c3338247108e29841c1809115a1024e01f82590126211c1b48850812700fc16c4091820605f201fc259007e0b3c11f829f012204841eb83ef048e1a244224091859e08fc14f803f04b21c7433082470d12210201fc2cf04b200fc16383ef08c60da441d84df108900fe1678091001a096416f8849069203940b480a103fa098c2278455064a024c01f887103560aaa12cc25910ca1e0c13ec46f0546218a12cc2cf059a118c12c83ef099a0b3c166823f08c609641f7829f04fa20ea12cc8570546096216fca51053f0a7c3bd42dd906a1fac15d86ba85b3138441e42d58d7e0dc434c86bf0646180a169c71f078e1b0a167c24308f1087610e80a4858f0fbc42742c385861c920b3c24d02cd0b1615081ab10e108fe11f87c48587063c36441fd86fe0d4449a404d809a07f2070c04d01c102ee02680ba83ef01340fb42b3809a0b7a125c04d049502d602680b482c301340b042ab809a25020b1c04d02c5029602680a48047013401142a1809a293a13ec467063208b413e8476847f1efc1f787c282cf103404081fe808f08b42348167095a011c11f429f8f020fbc3c1429d906e24cc42c42998eee1c6432e84ab10550a3e202838e811b25445244053849a07e2026c04d0ac601342c1808d14d2014a145c24d05150236277808c85170204206820084fb0edc197427186ee0e5a029c5ad009b014c026835514bd09a61bb847284cb10241f0426386fe03f2130c6e106961b6a12ec48f090e10b212cc81711b2136c47142518d7a007435c424f880e0162120c34f04630ddc07e420984ee0b620fec0e101d9046e0b4837b02350156178805482a30e840a8839683f7223c46941f58dd61bbc1f486e883e712542448934810712941bc843705c602e4171808305b907c61a884d7088907be24684970622093433d869308da0a8c34841d5869e086a0e7c283043506ce1a9829e8347087c0d141a98e1a191408486fe83471234131412189c61c92073c12104a9011e5688245008e2a3c10440e181c2039c011405d87b601720d0c271058d060e1aa82a083030dc40f841478816139a023c147008d05fe252843e82f30d2c52c40cd819a1d220bbc2b7037e0ad20b2c323013d04c61828a5e819b04c43ae40c7819a031c09740ef86a203ba098c16514e61d6c39083ef02621d420b7c0d5122d05963908355094a05941cb83770e6613143ae4131841a15e42bd873d06961ccc143845102e6039c0708a4f032e04c20b2c38314ce1cf20afc15f11c2105c471415f8826105446f413b80ee07b205dc0bb086d04e60c083be816f0a141474089816e0222002c00505da06a2098c1f7020d02d605a87b503ee09f4473412387560a2a08dc24d026d044e0b681d28137026c5098a0703c2283207ac28304c103c61a5834281d722ec24f409b813629040f28a3a8137079c0f18a368127122c4a6409185860b141b2886480e7125421b406f815a073a02ec307083900f654680f0807700ac002c0af000900b609780ef0121006e3fe865b01b61c5200cc03f08ba117c1348178802f05940e840158df21a9c0c787a0801b04c4016806100320ca4201809d00360054006805908a50036030805d06b200b400c820f043e006c04d809d002a003419483931276114a00ac28706a60f5400a82b2801b01741ac801907ea044c19482e90136024c00b800d01d600ec1a4835514a205bc167852a8077005c00680eb0a26040200cc02d0076046c0988019007a153c2a281230a4e1554031c37b02d224c201ec13100320184194805d007601cc036803d0af6) (q (ReplayFast.packedGroup 6 0x3c0488a51046e03541a480130cfd024623483c70c7608341a482c70c7d02160418041001e19443298639031e0b0411d827301aa0904327408381060104113800f00a2294411b834901aa0214009c25b094a09a4111837702a211340098a75089e11541674085801e018414a880a80a30f1c1138469001e294411b834901aa08d41dc8441062e111402886b28107010400780830ede09540ad82690f41020e020800f01061a840428257041e1a9c04a8222810b056c13486a681070054020818f149a08ec11a834908ea035421e83c104e603f4041820f0682093a041c1ed0276049c12b8768809b118c04140418082013434d80cd0dea0d1438040838a3e1282026c041009a192c33583c70c790136020800f009a1e340308069852a1fda026c041002a0f3c007806900be0144026406984561a943c2876b0f2216242c3818f00ee09b40f68a4d0422084c16081c50396083c1a4827904ea00d4004804900c2275c0d88336808300540208069041a0d2c0078739048e044a034c6f30df603c437b404180820054034805f002a0104034800f00c2020c0c782950cb1020e14a863a80d3192432886530a0618e2020c4ab01b613ac1a584f10f2d0056007804100290136357818f0fed0106202837d050602a41738ac3056206cc43a4015802a0104234847b06920484026872e80a3018414a404d802a01040078a5106920484030829505e1010600786a50f1a1e4437a818f074e08341a4851d0781005600a8273009a23b41a4834b024219c200ac0410029013600a800f09560334026805104e605e4160873a80a3249c10d404d819a010413981790e760ee404187388083003c0268ac3124e0ada00ac015008219043288653065a18e2020c015008209cc02880cd05821bea028c4eb06920d2c09087948083003c0268ac3056e0d24275816b0ded005600a86a90d2a18e41dd84f4802b0054320818f0ca10056007801504e60104561846308f60d2415b401589ea033437d83a701060052026c40501ba0b9c1b9887500d1010613983bb051e1e82011c47b00461c9c09d820f00b21cba011c34b0e721ca402c820f0275003e08380410622003c01f802305261154128804d07da051c427404d8c060ddc4254023801e01040268107062202141bf8251007e00343018455064a0c9c01182dd02990136007808506ee041c020831104a201341f6805110c10136007808506ee0134083804105320c441288469007e216c361882708f6180c1a4832301260a2c4214085820e0104121404d807e003c20482ea8083013400781070e3e0fac38e822f001a100c3da82a10082028438d804d81220132028c22706b60c5c301404d801e041c0268085009a041c1248280809b0144007804d06ee068c301845500be061c4a5404d909a042c0d18227001e0134528823706b60d2406a831700be096c076827310461b040e689050801073615f883e8347003c02884030082003411787b5054202843bc410b8216014602683eb001e041c42a877b044e068c412835b0a0a0c5c028884083470bbc424404d801e041c3be885b0d86198c11382150806068c41381cd069208dc06a825b10860134145c2bf04e614020e6c10714a21df20d1c10702160852042c1cd080e087c0d184830336021410041cd880e0a34241414786ee180a085c40305d6003e083810b028e00fc1888251039a066c1458299001e083c14883ed10c212e45374291820e094c3f7400f849a102c007428b820e12ac128409180020242140c84b07d621220a3c10b0492042c083884b07d6212409ac111034604d40a3400f8516080403f800e842b1df416988528217042c10a871706961c6210ac1070522094414082c507da0cec10a8860858b216c10a86c28533198c1f68664852311d4048800105221aec3dd8775068a20ca148c359030e23d44a5827307460bdc195823308810a063e183ed0f8109463be83ed0f01090e42783ed1095085611382c88217294408541cd90620fb441a410b820e13ec3be4107820e033c0484107858a0a64083810b007d041e0e68299007e0b14121837708f60d241488299007e217410a810705021c1c15d8722842b094416a41cd8532041c01f885d0efe1a8c3c087670c8e1dcc10a807703d207343b042c586861de2148c37701250a0614c803f05020a441d582c486870d1c0c38342868f0a6401f83ab10320f241488281092a1c6c162c2c50c05041e14c809110ba23e40c383d504e600041a3810706850d1e3bf86a30c8e1dcc231850103d60fe4250434380be1c6a128c2510d8904ae0ad80d50255042e16e80ef00820c9c08542c5801a113c16242dd86a207ca083c3d50522100c020800d0f6a041a14fca510f410a6604880cf053e0b741a1834b0e320d0c1a5834901220a641e783470eee017c0c381f307910d1e3bc80470f790d0e1a186f085330d1c1a58298868702441a18a4c868f1bc41a38343830e0d0a1acc48500be191a1a3ca510c8e08e606d823906610d0e1a38818853f024414f88f9030e0d0a14fc09111f2061c000835906c20a7c3f643618cbe121438d435986b2024219ac32f066a0c6406d86f686b30f541a3c27311d90d0e3ba805f0e2d0a7e1a4834b053e1dda19dc3ed0d8d09fe13f87e486530a1c1bb834f01250c4639183ed0e3d024e00680930622) (ReplayFast.packedGroup 6 0x1c007801300c20142009ca510016001c007834b00c2011a005c013001e002c08a8495050e0102009c0350016033c528826100261f341a2888c802712b413088a9068a1f42005c00f006a002c009828706fe01064938092802700841f68013006b003c004837b004200341aa81690066035406f80b509120e6c1c18315095e0332010c00700421e9c020800908d20084003800f006a027c18b874b044e233c22083b904690106007800905e600d6010800701b90086003803500421e4c256879a8043001c0078009006a010437e80e5048209cc01040418012001c01a800f0f3601042568792808303942284035801e0d54004816906f600d40728037867e031c0ab8016806b003c0038009032e089c17a803386f605a41aa833f019603e424683a08013003c005803500120ca44968273006e01040bc80330e1501060198708806f1bd40bc86f6806b0024005800f006a0fbc37d80330e1d00d6004800b000e1bf4007871300670954530815b126d002601a803307de0fb4004800b001e0ddc003832903aa116434287a904e60a0c18a860310e60c5c19188bd05d2148c52940358016003c004834f00660fbc1948377006e075414182d9054e09bc01a800d001e0d3c1bb812f000e180c22782a10356107c1ef40358f561e5c20984af09ba0e0c0c0879c80670024007800b0652001c0ea827300c200841138007001e0ca423183770c060c5c02f8441077201a2010c4630f621eb41d382c100d60354119835d08990026004800f00420fb4019878f00c20a543fc403387da002c007892d05c609cc27a4021800e118c0048021006612ac347868b044e143c23d40338042003c0038061052a1fea010c00f001624b413980070f2613d432a4009806a0d24019804d019e003c26580210116002c004804101e90026007892d04e6297c03084cb019e0f3c27a80090083003c52f82a7001a017c0c383c9091212541d0815102da0292004c0070b0e16243c887850d4a01dc28082a9057a1094215830d03da07a4115818d03120724024800913ae01744ee4035801e002c4968273006a294405c4035809a0f3c0504033809a033c00784cb076a0f3c005800707e2145c4968273006619b42568678806708ac27a87930bf222742fd88690dba0c5402f850101b2062415e815880430674091400b801e002c027802101220fbc3a240218016003c027800f001602441f7809501220fbc33f80210692003c005809107de1e8443788cd062a035412d88b704360afc4528273063e0b5c092836280430214048400b841a03c404883ef07da003c0058021015211a423d834911960a1410d40218016003c2658040801702441f6800b0f46089c445849d0d01002e020809107da003c06780a9044e29441a48035018622342f586690bde219c36d807700be0c540c380330312035c40c827300c2140415482bd08560c3400581e9001212cc0e48357004206d44eb40c3893a06ba00ac0150f1502e63258a590c990246007809101da0a1c05c80070186003a05cc09101da003c00380b88187292c10d4091800e1d2c06180070121030e007804101860a0c17d800e8187010407e8101000e29441a4822708d20c5406a805f04b606440c583b9088208b406a80c304b6089c23483cf000e22cc43588a3057e0c840ee8a89047a082c0244101800e1e9a07ec007119d025604a87a081730a1c05c87a681eb192c1a5864c81432944050816b0f1103c6288872e81db001c3d380dd911e294205cca51044e0d2418d823481531e2c32780db04421e52050c33501b608e41398221030e20643cc409594a20d243db80f4812323441f588ce810b0fbc14f40838a1a1e32020c00700820832035c237005e089c3b1406990260a543d6404d800e003c1068061009a01443c983ef0f19014602883ef0ff60a5439a405180d21cc2026c34b008f011c1f788030f360a5439f40478e76200414a87968083223c1f7888880470d4c0e7401586961e52003c007043e0132003c007002a06fc0074015801e005401184030171008e007804100460184003801500820144023880e80a30a543a34047800e01443884041800e1e8c1f587a0804729bc20b83d10045005600384630942005420b83d10f4a008e41680cc802b1e8c009c88b008e1f62003c00f002608341a481cf001a001c03088c101ca027c14482a1035608fc5458161030a04040dd80cb0292053a009c0070026003c006820d0692058c20c82a7036d004e009846304a6142c25040138eda11a4178847a800f003c00984cb07aa09cc47c8187079e108c1da83f10a2e001c00a80cd0082008c31b80cd068a190a011c00f0026052c26583d504e623e40c383cf08460ed41f88517000e0054066804108d2100c0358059041e008c129869680d70f54139814b0e5e05e439c40418de6190434a84630a0207ac15f82bd00d6128200ac00f002623e40c3814b002a017c32584ad0c990056007801311f2061c265814b0806017c0c3801500b2083c24286a502761e1200ac4850f15004e04180130c8a1904528834908d2010416380908027003c00a804101060214234847b06920244134822306ee004c0ad80d503aa04a413d833902060c0408c82550351024634e80cd068a1c0a042c6f30d2a01dc10683490df209a409580128107020c0208085044e))) (q (q (ReplayFast.packedGroup 6 0x124c24789c70032273c1ed89b3007606c401c400380620034028800307b6271c4e78019803206c44b340198056075c25f81a70059000e002805104ce06ac018800d079e11744e389b30a4200ec176840f0086000c4b3802b03ae12d425b84d902e2012c4df80190266262c04d80a915120652028c00d11f900ee158803e807308044b380190056075c4df8057025900c60068005133100360d88031000a00344748995079e257401d84bd034a031a018c005001a23a44ca803f015e0f3c249845f091e10944cd83db13220ac415a82ed069206c4001895d007600ac25a84b703b2136455b8171132601f400c825f121608040998051032a064c032807907de0cc4034400d879e003401c8427085627241ed89ad007e0ac4002826700b600ac08681d9096e26e455b83030032245401882d1118500e61e7800d018e06b401c405b83622592006c03f11ee10ac1e7800d041a23ec47b842b000a1174249848f07e6236c28a84d90362239402d892f055a08044788019009623ca006c00d0922121c22f8349056a0a9c0fd81510306029202dc8e5077623ba028c0050196242c48081e1120d010600281c2807b11740564039897e01ba013c205007a075a007c00b113d001601f800500e2123c249800d00da06d40e081bb12f223f44c5891900820144007805a80271fa420987e6800b1244224806101c2009c00282a7013e0bfc182805c800b002c04c834900c20384243848f00260c0c2168521056202cc0af82730032028c0d088ff139226d448d831d06320012009c09906920184070845d0072004c18482b10a4209cc01980e30342028c18c80dc81c7273c4d983d9036a25e201cc06101c2009c24884470886112408b830b007206d41f14039881e00e2051c32f0341026603080e1004e0a6c0988a5f0922112415382ff00bb0c1c08b800b1176057c4e64027814602641aa802700ba0b82070c0e106aa092c0c18491090e08940a8821c81c3083c00580df84a62032059c41b02be273a04fc30704b900fe005803e80cf0f34033403f816600fc13e809e807f00fc000885081bb22d41f488ae81b31f740c7870481af002c3fe40818002029a033c0670101034e0338a9481a32b043a140cb819607940f3897a8197256c0f1895c818f001c1f94067801615fc03385a88187101421940c184e60354118403782d200dc07780e5026e03441e940bd84a62b04107818703b607e2040c25304aa085c040409d850e0272010c0d3004102ee005875e81732b0402c40b7879a00ca05ac229059102ce05980070f0502ce53987828103089c5378a6100be296c17e81450181005e201801680131ce4004874c80b3002c3ed4011830e063c05b88be800302cc000801106a202cc0058725106e0204333401180b20042059c0590166074a02cc403099e016418481bd084102ce0598403094a06ec21b401188061294008842c816712944a280b301fe0042059c8f908061294059834d017502ce2528944815b1ecc1f487ae81270b6c04940a9815a05d4015813e814f002c448405b80b6029a047c4cb000102263e98885098e1d02040c4c70f8901fe040824d0816066c0888956806700cc3f140539582061c12981c7041e0714029407589ae135415240338eb22b040e381870112083c0e281e10dd600cc0dc824d02ce014c03a81f910f2238446f840b11ae01fc21a83a71136082421583bc8113094c40d407f903600cc126837f00e709540ad808480671a34023881a802f00cc00040118016004400b8724802312941388011072e0744253837b09aa006a008c017094a0e5c1b7849502fe103c008808f02990046252839706f605fc0e88073043e022400b8271002201fa039c4a500e5023e1d18829108e0be4431407f91ea1c9442c88290cce1b2414e807e802f05fc252839703a20dec0b68017001609c40ad824914be0c1c05285430bca16042ff808f0abd014e20380528127024c3aa40a180161eca04fc09f000e219204fca7310c901460288632813b027c04e817280670a1c019810e813f102c1d781990209027622a819f0541021e1bd80e5051a021a04ac28702e500863e4802101c20992049c75f07d21d62048c37b02d2007a045c90d00690216017816f159901261a780488107063c11d823501aa10f4489824080ff063c03b8a02809303cc024403388aa00cc05e406b882e0e72026c4a5009901a603b86de80b3100c02c405d927205da02ac00b10a101461b6855e809b11f416f4039807203aa013c2cb01490016013800480930ddc2528223055e054453a403581ca00d2023cacd01ce00ba020c07100da07fa01bc48d03f900d60b4837b049a04f403f82a501de0d4414b82628013119c004403381d2038c0fb402d81660152009c099002500861d6827e802b25840164013813a0aca007c0070679002e0038a72801311e4003c00f000e002c0048355001a00cc06f81f30169001e0098007002a0832009c00b001e0bcc004400b800e00841f7800b0f2e020c0b5400b8016001c01083ef0f56003c3cb8009121a0da404f87870f3a0c5c46e400b80420fbc3d08007800e003c00488c10512003404f82a108aa113c005890d02ca004c01083ed07de232c0d583df081e1d14466886f116e017c1ff8187038a0612009c007001e0d3c1bb800901ca05a401b40078016) (ReplayFast.packedGroup 6 0xc3c1398349043600fa00fc0ad00bd00360048029054611b4044803c8013001c00680090056009c01d8045003e0282022c0090056003401380450186012a022c02b00ce00ee0618064804f001c0138093017e01ba017c4a1082600a2013c00d00120934012c08f00e5007e013806a801b002400380570132019c0284009800e02d405d4007800e002403d8007004a007c5608229001a01a2012c00700b1007e0038059003e00bc03d401f814e001e03d800700ea007c036804d00a600ea00fc00700ea00040058025003d001e03d8025000e000c00080b307060302003c07b00b600942118081159a040c00380db008a018a003c33309820c5c21c808b123e001a040c0010016108c08f8ac1031e018e114825504a62b3412280b10282080c10c80c502b9016e012824900b60004031407b812e000400580790132035c012806f038e11bc0e284a1081e033c000800b030e063c032821f04b201ec02484f7011901fe000809680c7007c0054025804a035404b402580fe0094026807500a601b402680810195009603f8025007e018c004402580fe0094203824d02aa024413b81350015024605e805c804b009406a80b8804b09cc0c388f5001609dc0c7809100d20b0c2078025008501fe06980d901aa09cc03f4045808a02ac114800c80ff002403f80690a321214005818711e9036605380d584e624b401f40d380060354026803b808e00ea017c003005e000c20380d281ab000c20380d1005e034e06d80ad01790346124805881572b04055823a80e30a1c03840cf858200a2065c313001502ce02084a3087602cc01440bf921200a2055c04501b60132047c0bf0156032c1c0808f00ba02345608229093212541228253017a078404840cb894610e406540cd8032028c15d804281570dec05580be81970d7c01440c9924202ea063c0e501de00a408d8317114200da061c2c9005100ce05b80328167002c1d383c1059202ca060c2550012056c0e9803e800f047400340bf86ea001a05bc371000d022e1b78006810f021c045407b894a030a038c353017d000e05a80bb00f201ec207840700e2001c004800304a6083c16640b580520a8c236809a80f7009404d407189c2026a030c00100b1008e011803e80bf02f4022402b8452089c0284029805201c4066805f005601ea02fc071008e017a01cc18f04760304135402980c2017c038825300520332015c05f00a600e2005c00b0055004e00580128167002c06c408980160222057c00b095102b600581ee8157002c3ea40a98016183a052c00b0c69028e00588b4813f002c3e9409b80161d0204cc00b0f71025e005880c8127002c410409180161b5a047c00b0e55023600587f2810b002c43d407f80161a0a03ec00b0d2501ee005869080f3002c38a407580161cda038c00b103d01be005877080db002c36f406b80161bba034c00b0dcd019600586b680c3002c376405f80161f9a02ec00b0f95016e00586ac80af002c3f4405180161d92026c00b0f9d012e00586aa8093002c32d40458016195a021c00b0dc50106005869e807b002c33d403b801619ba01cc00b0fce238c15d82550dda056c12680bd092a021201bc323000d00ce08b8006806305f4003402d86fe0d4401b402b902a1f740158687008e1d52015c8af08da128c1c48387102a11b408f862b04aa094c25080b1040e034a014c94f1581009e0468ac08033002c402400380060132008c9210011003612981e10489001e0058019117e001c0c38011004e2324203800d049a087c0fc81c50732103c48788c6804f20243a180670f3d001e4638019117e0e9c01f8743000e21b4006823b08960f0406a888704e60d4c131401f831e09aa00dc273009200fa00cc011003204d446440198022033c05b40118dca1f5c46380b50e85001e006801111921f5c00388bf00fe023c46386e500d600ca003c7d7001a202400386e500ea1d0a003c0070fad00460068011117e01fc20488c70dca1f5c00c83c9030e0342008c03f0e86006c37280111285006e3a1800d0036059c0c389428037071448888c680330e94019400d801619f400c800d008e1f5a00cc00b0e8500360058808800f0c4c3a14003807e01840014005801622b2001c003000a0b92001c01902b6095400c80ff01f600fc243845f01ae000c49289c3000e006c048880c80070014015800d000610ac0bd845d14e6205409c87148033001400181c3007e007c00c81870476002200cc03f003e00ac475800d00060064005818700521174004802700be1eba013c0c9027210ac4b9805f004d007e2488487003d00ae0508005000605ec02f80ba8033000c020400d801a00144748005132a03dc07d8929128e050c1298044801b001448e800b001a117c129801a801b002c01f84870122037a003c34b0155000e0018005000e265402d800d03c201ec4c2400d800a000c00389c70362124c247800d0059001e00181b1003201ec22e802b0126001c019803100be00f2018c00708ba024c002818f11b610ac212841b133500ae002899912ce07844c54019800601ec00280030926123c0d881f9005a26644c582030032259c01580970852106c4e7402d88ba001c0fa40198362000c47e800708ba001447488f70856236c249848f11ca24bc006c07b03f1000e00688fd000a000c018800d079e)) (q (ReplayFast.packedGroup 4 0x1940498007003211b403c8903003a0e0c01881df013100160018009000e001401b8095007d00260038005006e02dc001807100a900160018005013e11b41c2849f00c2004a002c003000e1384054809b019a011c00b803c800700340058005001209340018025012d0036003800500120dfc072816906a2046c01a801502a60cfa005c059000a00240038087018e0172004c00b00060024006803f00b2020c003400d8012032c0014009800a001c016806880070024001804080130014003802d000a001c04d800b06fe0042002c005000600340248099000e006408480370012025a006c00500060034203801f000a000c023800501a20036002800d0006008c023809f08da004c2504023807a01f400dc46d005d00360038019009202640848037012e000c004c1f1000d0016011800d004e001c00280190092023423684e100ee128c04b83830036002415c82d6800b002c003802b000a0d4401c809a8057002c003846d09c2128c05b8037070624840604027800e0194021825508da056c251806907060aaa011c00d001600a4011804310be01aa011c02305760a8c23680188047001c04280a3003a02dc01b80c88023138401b801080430084003400f809e0152006c023000d002601b8032800f001c004800d001e01f405d80af09ea) (ReplayFast.packedGroup 1 0x9000e000c0028001013a00fa000c00300120004054801b01490026001800f000d00160018005001200840464009800a000c03f8029000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16476 : (runProg 6 (evenMask 217) (s16476,get4 s16476 0) p16476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u95 := (R (R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16476 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5619 u96 96) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R Z6950 u31 31) u95 95),Z1128,Z1128⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4594 u48 48) u107 107)⟩,⟨⟨Z293,(R (R Z5757 u107 107) u117 117),Z293,Z293⟩,Z1746,(R u126 Z3197 126),(R Z5037 u48 48)⟩,⟨⟨(R u76 Z594 76),Z6046,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u71 Z2018 71),Z3645,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u65 Z849 65),Z6468,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u126 Z2394 126),(R (R Z4308 u90 90) u124 124),(R (R Z5451 u36 36) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5650 u96 96) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1224,Z7076,Z1224,Z1224⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4664 u48 48)⟩,⟨⟨(R u71 Z329 71),(R (R Z5792 u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1788 u36 36),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z653,Z6144,Z653,Z653⟩,(R u57 Z2100 57),Z3866,(R (R (R Z5359 u36 36) u90 90) u117 117)⟩,⟨⟨(R Z915 u90 90),(R (R Z6580 u31 31) u95 95),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2506 u104 104),(R Z4400 u93 93),(R (R Z5488 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5681 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7641 u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z5828 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1883,Z3372,(R (R Z5251 u36 36) u48 48)⟩,⟨⟨(R u7 Z707 7),Z6292,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2186,Z4112,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z6672,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4464 u96 96) u124 124),(R (R Z5527 u36 36) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5702 u36 36) u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u1 Z1677 1),Z3018,(R Z4996 u36 36)⟩,⟨⟨(R u76 Z470 76),(R Z5866 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1973 u104 104),Z3472,(R (R Z5278 u48 48) u107 107)⟩,⟨⟨(R u76 Z785 76),Z6376,(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4260 u90 90) u93 93),(R (R (R Z5419 u36 36) u91 91) u93 93)⟩,⟨⟨Z1077,Z6794,Z1077,Z1077⟩,(R Z2662 u116 116),(R Z4540 u117 117),(R Z5578 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5630 u96 96) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R (R Z6973 u31 31) u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2815 126),(R (R Z4608 u107 107) u117 117)⟩,⟨⟨Z297,(R Z5768 u48 48),Z297,Z297⟩,Z1753,(R u126 Z3201 126),(R Z5047 u117 117)⟩,⟨⟨Z609,Z6056,Z609,Z609⟩,(R u71 Z2023 71),Z3690,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨Z869,Z6484,Z869,Z869⟩,(R u63 Z2420 63),(R Z4331 u91 91),(R (R Z5464 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5661 u36 36) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),Z7127,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2888,Z4684⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1813 u107 107),Z3318,(R Z5216 u91 91)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6190,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u121 Z2128 121),(R Z4060 u90 90),(R (R Z5364 u90 90) u107 107)⟩,⟨⟨(R Z942 u20 20),(R (R Z6600 u31 31) u95 95),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2518 57),(R (R Z4415 u93 93) u124 124),(R Z5494 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5687 u36 36) u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R u121 Z2952 121),(R Z4955 u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z5835 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1920 u117 117),Z3385,(R (R Z5256 u36 36) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6308,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2242,(R Z4208 u36 36),(R (R (R Z5399 u48 48) u90 90) u117 117)⟩,⟨⟨Z1027,(R Z6686 u104 104),Z1027,Z1027⟩,(R Z2610 u116 116),(R (R Z4486 u36 36) u48 48),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5714,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1692 65),(R u57 Z3022 57),(R Z5014 u48 48)⟩,⟨⟨Z484,Z5986,Z484,Z484⟩,Z1977,Z3501,(R Z5301 u124 124)⟩,⟨⟨(R u76 Z797 76),Z6404,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2344,(R Z4276 u90 90),(R (R Z5432 u91 91) u96 96)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6890,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2667,Z4560,(R (R Z5584 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5639 u96 96) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,Z6986,Z1184,Z1184⟩,Z2826,(R Z4624 u48 48)⟩,⟨⟨(R u7 Z317 7),(R (R Z5772 u48 48) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1758,(R u126 Z3205 126),(R (R Z5052 u117 117) u124 124)⟩,⟨⟨Z626,Z6076,Z626,Z626⟩,(R Z2053 u36 36),Z3754,(R (R Z5347 u90 90) u96 96)⟩,⟨⟨Z884,Z6506,Z884,Z884⟩,(R (R Z2452 u107 107) u127 127),(R Z4348 u91 91),(R (R Z5469 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5667 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z7301,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,(R (R Z2927 u104 104) u116 116),(R Z4712 u117 117)⟩,⟨⟨(R u7 Z342 7),(R (R Z5809 u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1867 u104 104) u116 116),Z3325,(R Z5239 u96 96)⟩,⟨⟨Z691,Z6244,Z691,Z691⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4080,(R Z5376 u90 90)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6644,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u121 Z2547 121),(R Z4428 u96 96),(R (R Z5503 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5691 u36 36) u48 48) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R u121 Z2957 121),(R Z4960 u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z5844 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1924,Z3413,Z5262⟩,⟨⟨(R u71 Z740 71),(R Z6332 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u76 Z2281 76),(R Z4220 u107 107),(R (R Z5404 u90 90) u117 117)⟩,⟨⟨Z1044,Z6715,Z1044,Z1044⟩,Z2620,(R (R Z4498 u36 36) u117 117),(R (R (R Z5552 u48 48) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5738,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1704 65),(R u57 Z3033 57),(R (R Z5022 u48 48) u107 107)⟩,⟨⟨(R Z515 u12 12),Z6002,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u7 Z1987 7),Z3519,(R (R (R Z5315 u36 36) u90 90) u91 91)⟩,⟨⟨Z811,Z6428,Z811,Z811⟩,(R u126 Z2380 126),(R (R Z4286 u48 48) u90 90),(R (R (R Z5441 u91 91) u96 96) u124 124)⟩,⟨⟨Z1105,Z6920,Z1105,Z1105⟩,(R (R Z2689 u20 20) u36 36),(R Z4564 u48 48),(R (R (R Z5596 u36 36) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5644 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1205 u20 20),Z7062,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2857,(R Z4644 u124 124)⟩,⟨⟨(R u71 Z322 71),Z5780,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1763,(R u126 Z3209 126),(R (R Z5196 u36 36) u90 90)⟩,⟨⟨(R Z649 u93 93),(R Z6094 u116 116),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u57 Z2086 57),Z3799,(R (R (R Z5354 u36 36) u90 90) u107 107)⟩,⟨⟨Z897,(R Z6526 u116 116),Z897,Z897⟩,(R Z2502 u104 104),(R Z4384 u93 93),(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5673 u36 36) u48 48) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7513 u31 31) u95 95),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u57 Z2940 57),(R Z4922 u91 91)⟩,⟨⟨(R u71 Z363 71),(R Z5820 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1871,Z3353,(R Z5247 u36 36)⟩,⟨⟨Z702,Z6268,Z702,Z702⟩,Z2171,Z4092,(R (R (R Z5383 u48 48) u90 90) u107 107)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z6654 u104 104),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2564,(R Z4448 u96 96),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5696 u36 36) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1659,(R u121 Z2963 121),(R Z4985 u96 96)⟩,⟨⟨Z457,(R (R Z5858 u117 117) u124 124),Z457,Z457⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3441,(R Z5268 u107 107)⟩,⟨⟨(R Z754 u95 95),Z6352,(R Z754 u95 95),(R Z754 u95 95)⟩,Z2295,Z4236,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6719,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,Z2632,Z4516,(R (R Z5567 u48 48) u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5745 u124 124),Z268,Z268⟩,Z1731,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5026 u107 107)⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z6012 u104 104),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,(R u7 Z1995 7),Z3548,(R (R (R Z5320 u48 48) u90 90) u91 91)⟩,⟨⟨(R u1 Z825 1),(R Z6442 u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u126 Z2388 126),(R (R Z4298 u90 90) u117 117),(R (R (R Z5447 u36 36) u48 48) u91 91)⟩,⟨⟨Z1124,Z6934,Z1124,Z1124⟩,Z2735,Z4577,(R Z5612 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5622 u96 96) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z6951,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2809 126),(R (R Z4595 u48 48) u107 107)⟩,⟨⟨Z294,(R Z5758 u107 107),Z294,Z294⟩,Z1749,(R u126 Z3198 126),(R (R Z5040 u48 48) u124 124)⟩,⟨⟨Z599,Z6048,Z599,Z599⟩,(R u71 Z2019 71),Z3649,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6472,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2401,(R (R Z4322 u36 36) u91 91),(R (R (R Z5452 u36 36) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5656 u36 36) u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1227 84),Z7081,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2878,(R (R Z4666 u48 48) u124 124)⟩,⟨⟨(R u71 Z331 71),(R Z5793 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1790 u36 36),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z5210 u36 36) u91 91)⟩,⟨⟨Z654,Z6148,Z654,Z654⟩,(R u121 Z2115 121),Z3868,(R (R Z5360 u36 36) u90 90)⟩,⟨⟨Z917,(R (R (R Z6584 u31 31) u95 95) u104 104),Z917,Z917⟩,Z2507,(R Z4404 u93 93),(R (R Z5489 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5682 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,(R (R Z7654 u31 31) u95 95),Z1464,Z1464⟩,(R u121 Z2949 121),(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R u1 Z396 1),Z5829,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1893,Z3373,(R Z5253 u36 36)⟩,⟨⟨(R u7 Z710 7),Z6300,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2187,(R Z4116 u124 124),(R (R Z5395 u90 90) u124 124)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6674 u104 104),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2596,(R Z4472 u36 36),(R (R Z5529 u36 36) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5703 u36 36) u117 117) u124 124),Z194,Z194⟩,(R u1 Z1678 1),(R u63 (R u57 Z3019 57) 63),(R Z4997 u36 36)⟩,⟨⟨Z473,(R (R Z5869 u117 117) u124 124),Z473,Z473⟩,(R Z1974 u104 104),Z3489,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨Z788,Z6380,Z788,Z788⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4266 u36 36) u90 90),(R (R Z5428 u91 91) u93 93)⟩,⟨⟨Z1079,Z6795,Z1079,Z1079⟩,(R Z2663 u116 116),Z4544,(R (R Z5579 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5632 u48 48) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z6976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2816 126),(R Z4612 u107 107)⟩,⟨⟨Z298,(R Z5769 u48 48),Z298,Z298⟩,Z1754,(R u126 Z3202 126),Z5048⟩,⟨⟨Z615,Z6058,Z615,Z615⟩,(R Z2024 u104 104),Z3691,(R (R (R Z5343 u90 90) u96 96) u107 107)⟩,⟨⟨Z873,(R Z6486 u116 116),Z873,Z873⟩,(R Z2423 u48 48),(R Z4332 u91 91),(R (R Z5466 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5663 u36 36) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1245 57),Z7148,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2897,(R Z4685 u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z5799 u48 48) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1817 u107 107),Z3319,(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z6200 u31 31) u95 95),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z2140,(R Z4064 u91 91),(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R u84 Z947 84),Z6632,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2535 121),(R (R Z4416 u93 93) u124 124),(R (R Z5495 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5688 u36 36) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2954 121),(R Z4956 u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z5838 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1921 u117 117),Z3386,Z5258⟩,⟨⟨(R u7 Z723 7),(R (R Z6316 u31 31) u95 95),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2245,Z4210,(R (R Z5400 u48 48) u90 90)⟩,⟨⟨Z1030,(R Z6688 u104 104),Z1030,Z1030⟩,Z2611,(R Z4492 u36 36),(R (R Z5540 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5722 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1694 65),(R u63 (R u57 Z3029 57) 63),Z5015⟩,⟨⟨(R Z491 u90 90),(R (R Z5994 u31 31) u95 95),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1981 7),Z3503,(R Z5305 u124 124)⟩,⟨⟨Z799,Z6408,Z799,Z799⟩,Z2345,(R (R Z4278 u90 90) u107 107),(R (R Z5433 u91 91) u96 96)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z6892 u31 31) u95 95),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2668,(R Z4561 u48 48),(R (R Z5588 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5640 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1196,(R Z6990 u116 116),Z1196,Z1196⟩,(R u63 Z2827 63),Z4628⟩,⟨⟨(R u71 Z318 71),Z5774,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1759,(R u126 Z3206 126),(R Z5054 u124 124)⟩,⟨⟨Z629,Z6080,Z629,Z629⟩,(R Z2054 u48 48),Z3756,(R (R Z5349 u90 90) u96 96)⟩,⟨⟨(R Z885 u20 20),Z6510,(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z2453 u107 107) u127 127),(R Z4360 u91 91),(R Z5470 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5668 u36 36) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,Z7314,Z1296,Z1296⟩,(R Z2928 u104 104),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R Z5811 u107 107) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1868 u116 116),Z3326,(R (R Z5240 u48 48) u96 96)⟩,⟨⟨Z699,Z6248,Z699,Z699⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4084,(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R u84 Z999 84),(R Z6646 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2548 121),(R Z4432 u96 96),(R (R Z5506 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5693 u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2958 121),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨Z436,(R (R Z5850 u48 48) u124 124),Z436,Z436⟩,Z1928,Z3422,Z5263⟩,⟨⟨(R u71 Z742 71),Z6340,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u76 Z2283 76),Z4224,(R Z5405 u90 90)⟩,⟨⟨Z1046,Z6716,Z1046,Z1046⟩,Z2623,(R (R Z4500 u36 36) u117 117),(R (R (R Z5557 u93 93) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5740,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1712,(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R Z5023 u107 107)⟩,⟨⟨(R u76 Z520 76),Z6006,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u7 Z1990 7),Z3521,(R (R Z5316 u90 90) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z6430 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u126 Z2382 126),(R (R Z4288 u48 48) u90 90),(R (R Z5443 u36 36) u91 91)⟩,⟨⟨Z1113,Z6921,Z1113,Z1113⟩,(R (R Z2691 u20 20) u36 36),Z4568,(R (R Z5606 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5645 u96 96) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u20 20),Z7067,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4650 u48 48)⟩,⟨⟨(R u71 Z324 71),(R Z5781 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1764,(R u126 Z3210 126),(R Z5198 u90 90)⟩,⟨⟨(R Z650 u93 93),Z6098,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u57 Z2089 57),Z3800,(R (R (R Z5356 u36 36) u48 48) u90 90)⟩,⟨⟨(R u84 Z903 84),Z6530,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2503,(R (R Z4388 u93 93) u107 107),(R (R Z5478 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5677 u36 36) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7520 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2941 57),(R Z4924 u96 96)⟩,⟨⟨(R u71 Z368 71),(R (R Z5821 u48 48) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1876,Z3355,(R Z5248 u36 36)⟩,⟨⟨Z703,Z6272,Z703,Z703⟩,Z2177,Z4100,(R (R Z5384 u90 90) u107 107)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R Z6656 u104 104),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2576,(R Z4452 u96 96),(R (R Z5522 u36 36) u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5698 u36 36) u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u1 Z1666 1),(R u121 Z2964 121),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z459,(R Z5860 u124 124),Z459,Z459⟩,Z1957,Z3443,(R Z5270 u48 48)⟩,⟨⟨Z758,Z6354,Z758,Z758⟩,Z2310,(R Z4240 u117 117),(R (R Z5412 u90 90) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6720,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2658,(R Z4520 u107 107),(R (R (R Z5570 u48 48) u93 93) u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5750 u124 124),Z269,Z269⟩,Z1740,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u92 (R u76 Z584 76) 92),Z6014,(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,(R u7 Z1996 7),Z3613,(R (R Z5321 u90 90) u91 91)⟩,⟨⟨(R u65 Z843 65),Z6450,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u126 Z2390 126),(R (R Z4300 u90 90) u117 117),(R (R Z5448 u36 36) u91 91)⟩,⟨⟨Z1125,Z6935,Z1125,Z1125⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4579,(R Z5614 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z6953,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2812 126),(R (R Z4596 u48 48) u107 107)⟩,⟨⟨Z295,(R (R Z5759 u107 107) u124 124),Z295,Z295⟩,Z1750,(R u126 Z3199 126),Z5042⟩,⟨⟨Z605,Z6052,Z605,Z605⟩,(R u71 Z2021 71),Z3663,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨⟨Z859,(R Z6474 u104 104),Z859,Z859⟩,(R u63 Z2413 63),(R (R Z4324 u36 36) u91 91),(R Z5454 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5657 u36 36),Z35,Z35⟩,⟨(R (R Z1232 u87 87) u96 96),Z7107,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2884,(R (R Z4668 u48 48) u124 124)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5796 u48 48) u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,Z1791,(R u126 Z3304 126),(R Z5212 u91 91)⟩,⟨⟨Z657,(R Z6150 u104 104),Z657,Z657⟩,(R u121 Z2117 121),Z3906,(R (R (R Z5361 u36 36) u90 90) u124 124)⟩,⟨⟨(R Z938 u20 20),(R (R Z6592 u31 31) u95 95),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2509 57),(R (R Z4408 u93 93) u117 117),(R (R (R Z5490 u48 48) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5684 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R Z7791 u31 31) u95 95),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R u121 Z2950 121),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u1 Z398 1),(R Z5832 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1897,Z3382,(R (R Z5254 u36 36) u117 117)⟩,⟨⟨(R u7 Z714 7),Z6304,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2188,(R Z4192 u90 90),(R (R Z5397 u48 48) u90 90)⟩,⟨⟨Z1023,(R Z6680 u104 104),Z1023,Z1023⟩,(R Z2607 u116 116),(R Z4476 u36 36),(R (R (R Z5530 u36 36) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5705 u36 36) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1680 u161 161),(R u57 Z3020 57),(R Z4999 u36 36)⟩,⟨⟨(R u76 Z479 76),Z5974,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1975,Z3498,(R Z5290 u124 124)⟩,⟨⟨(R u76 Z791 76),(R Z6382 u104 104),(R u76 Z791 76),(R u76 Z791 76)⟩,Z2334,(R (R Z4268 u36 36) u90 90),(R (R (R Z5429 u91 91) u93 93) u124 124)⟩,⟨⟨Z1082,Z6818,Z1082,Z1082⟩,(R Z2664 u116 116),(R Z4548 u124 124),(R (R Z5581 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5636 u48 48) u96 96) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R Z6980 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2818 126),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z309 7),(R (R Z5770 u48 48) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1755,(R u126 Z3203 126),(R Z5049 u124 124)⟩,⟨⟨Z620,Z6060,Z620,Z620⟩,Z2046,Z3696,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨Z881,Z6492,Z881,Z881⟩,(R (R Z2448 u107 107) u127 127),(R Z4340 u91 91),(R Z5467 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5665 u36 36) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),Z7295,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2925 u104 104) u116 116),(R Z4696 u117 117)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5800 u48 48) u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1846,Z3321,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z680,(R Z6216 u104 104),Z680,Z680⟩,Z2151,(R Z4072 u96 96),(R (R Z5373 u90 90) u107 107)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z6634 u104 104),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R u121 Z2541 121),(R (R Z4422 u36 36) u96 96),(R Z5496 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5689 u36 36) u48 48) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u126 Z1546 126),(R u121 Z2955 121),(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u65 Z428 65),(R (R Z5839 u48 48) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1922 u117 117),Z3388,(R Z5259 u107 107)⟩,⟨⟨(R u71 Z733 71),Z6324,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z4212,(R (R (R Z5401 u48 48) u90 90) u124 124)⟩,⟨⟨Z1032,Z6706,Z1032,Z1032⟩,(R Z2612 u116 116),(R Z4494 u36 36),(R (R Z5544 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5730 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1695 65),(R u63 (R u57 Z3030 57) 63),Z5018⟩,⟨⟨Z493,(R (R Z5996 u31 31) u95 95),Z493,Z493⟩,(R u7 Z1984 7),Z3505,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u76 Z802 76),(R (R Z6416 u31 31) u95 95),(R u76 Z802 76),(R u76 Z802 76)⟩,Z2346,(R (R Z4280 u90 90) u107 107),(R (R (R Z5436 u48 48) u91 91) u96 96)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6895,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2671,(R Z4562 u48 48),(R (R (R Z5589 u36 36) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5641 u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,Z7056,Z1197,Z1197⟩,(R u63 Z2830 63),Z4632⟩,⟨⟨(R u71 Z319 71),Z5776,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1760,(R u126 Z3207 126),(R (R Z5193 u90 90) u91 91)⟩,⟨⟨Z632,(R Z6082 u104 104),Z632,Z632⟩,(R (R Z2055 u36 36) u48 48),Z3793,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z6514 u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2487,(R (R Z4372 u93 93) u96 96),(R (R (R Z5474 u48 48) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5669 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7503 u31 31) u95 95),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2929 u104 104) u116 116),(R Z4724 u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z5814 u107 107) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1869 u104 104) u116 116),Z3351,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z700,(R (R Z6260 u31 31) u95 95),Z700,Z700⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4086 u107 107),(R Z5379 u90 90)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z6650,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2560,(R (R Z4436 u96 96) u107 107),(R (R Z5513 u93 93) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5694 u36 36) u117 117),Z141,Z141⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2961 121),(R Z4963 u91 91)⟩,⟨⟨Z440,(R Z5853 u117 117),Z440,Z440⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3425,Z5265⟩,⟨⟨(R u71 Z746 71),(R Z6342 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u76 Z2286 76),(R Z4228 u48 48),(R (R Z5406 u90 90) u124 124)⟩,⟨⟨Z1049,Z6717,Z1049,Z1049⟩,Z2625,(R Z4504 u36 36),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5741 u124 124),Z247,Z247⟩,Z1718,Z3079,(R Z5024 u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z6008,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u7 Z1992 7),Z3545,(R (R Z5317 u90 90) u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z6432 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u126 Z2384 126),(R Z4292 u90 90),(R (R Z5444 u36 36) u91 91)⟩,⟨⟨Z1114,(R (R Z6923 u31 31) u95 95),Z1114,Z1114⟩,Z2731,Z4572,(R (R Z5610 u48 48) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5647 u96 96) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1220 84),Z7070,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2874 u87 87) u117 117),(R Z4654 u48 48)⟩,⟨⟨(R u71 Z326 71),(R Z5783 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1765,(R u63 Z3228 63),(R (R Z5201 u48 48) u90 90)⟩,⟨⟨(R Z651 u93 93),Z6126,(R Z651 u93 93),(R Z651 u93 93)⟩,(R u57 Z2091 57),Z3823,(R (R Z5357 u36 36) u90 90)⟩,⟨⟨(R u84 Z906 84),(R (R Z6572 u31 31) u95 95),(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2504 u104 104),(R Z4392 u93 93),(R Z5482 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5678 u36 36) u107 107) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z7634 u31 31) u95 95),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,(R u57 Z2946 57),Z4927⟩,⟨⟨Z387,Z5823,Z387,Z387⟩,Z1877,Z3357,(R (R Z5249 u36 36) u107 107)⟩,⟨⟨Z704,Z6284,Z704,Z704⟩,Z2183,Z4104,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨⟨(R u84 Z1008 84),Z6664,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4456 u96 96) u117 117),(R (R (R Z5525 u36 36) u48 48) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5699 u36 36),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u1 Z1672 1),(R u126 (R u121 Z2996 121) 126),(R (R Z4993 u36 36) u107 107)⟩,⟨⟨(R Z461 u12 12),(R Z5863 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1971 u104 104),Z3469,Z5274⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6358,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z2313,Z4244,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6730,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R Z2660 u116 116),Z4524,(R (R Z5575 u93 93) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5754 u48 48) u107 107),Z270,Z270⟩,Z1741,(R u126 (R u121 Z3156 121) 126),(R Z5034 u124 124)⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z6022 u116 116),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,(R u7 Z1997 7),Z3642,(R (R Z5324 u90 90) u91 91)⟩,⟨⟨(R u65 Z845 65),Z6452,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u126 Z2391 126),(R Z4304 u90 90),(R (R Z5449 u36 36) u91 91)⟩,⟨⟨Z1126,(R (R Z6937 u31 31) u95 95),Z1126,Z1126⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4580,(R (R Z5615 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5628 u96 96) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R Z6957 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2813 126),(R Z4600 u107 107)⟩,⟨⟨Z296,(R Z5766 u124 124),Z296,Z296⟩,Z1752,(R u126 Z3200 126),(R Z5045 u124 124)⟩,⟨⟨Z606,Z6054,Z606,Z606⟩,(R u71 Z2022 71),Z3689,(R (R (R Z5340 u36 36) u90 90) u96 96)⟩,⟨⟨Z864,(R Z6476 u104 104),Z864,Z864⟩,(R u63 Z2418 63),(R Z4329 u91 91),(R Z5458 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5658 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),Z7122,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2885,(R Z4680 u117 117)⟩,⟨⟨(R u7 Z335 7),(R (R Z5797 u48 48) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1797,Z3317,(R (R Z5215 u48 48) u91 91)⟩,⟨⟨Z663,Z6184,Z663,Z663⟩,(R u121 Z2119 121),Z4056,(R Z5363 u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R (R Z6596 u31 31) u95 95) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2512 57),(R Z4412 u93 93),(R (R Z5491 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5685 u36 36) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R u121 Z2951 121),(R (R Z4954 u36 36) u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z5833 u117 117) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1899,Z3384,(R Z5255 u36 36)⟩,⟨⟨(R u7 Z716 7),Z6306,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2207,(R Z4204 u96 96),(R (R Z5398 u48 48) u90 90)⟩,⟨⟨Z1025,(R (R Z6682 u104 104) u116 116),Z1025,Z1025⟩,(R Z2608 u116 116),(R Z4484 u36 36),(R Z5537 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5710 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1689 65),(R u57 Z3021 57),(R (R Z5000 u36 36) u124 124)⟩,⟨⟨(R u76 Z481 76),Z5984,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1976 u104 104),Z3500,(R (R Z5296 u48 48) u124 124)⟩,⟨⟨(R u76 Z795 76),(R Z6394 u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2342,(R Z4272 u90 90),(R (R (R Z5431 u36 36) u91 91) u96 96)⟩,⟨⟨Z1088,Z6889,Z1088,Z1088⟩,Z2665,(R Z4554 u107 107),(R (R (R Z5582 u93 93) u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5638 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R (R Z6983 u31 31) u95 95),Z1182,Z1182⟩,Z2825,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u7 Z316 7),(R Z5771 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1757,(R u126 Z3204 126),(R Z5051 u117 117)⟩,⟨⟨Z625,(R (R Z6068 u31 31) u95 95),Z625,Z625⟩,(R (R Z2052 u36 36) u48 48),Z3729,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨Z882,(R (R Z6500 u31 31) u95 95),Z882,Z882⟩,(R (R Z2450 u107 107) u127 127),(R (R Z4342 u48 48) u91 91),(R Z5468 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5666 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1254 57),(R (R Z7298 u31 31) u95 95),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2926 u116 116),Z4700⟩,⟨⟨(R u7 Z341 7),(R (R Z5805 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1865 u104 104) u116 116),Z3322,(R Z5237 u96 96)⟩,⟨⟨Z683,Z6236,Z683,Z683⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4076 u36 36),(R (R Z5375 u48 48) u90 90)⟩,⟨⟨(R u84 Z997 84),(R Z6636 u104 104),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2542 121),(R (R Z4424 u36 36) u96 96),(R (R Z5497 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5690 u36 36) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1547 u90 90) u93 93) u96 96),(R u121 Z2956 121),(R (R Z4959 u48 48) u91 91)⟩,⟨⟨(R u65 Z430 65),(R Z5840 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1923 u117 117),Z3412,(R Z5261 u48 48)⟩,⟨⟨(R u71 Z736 71),Z6328,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2279,Z4216,(R Z5403 u90 90)⟩,⟨⟨Z1038,(R Z6710 u116 116),Z1038,Z1038⟩,Z2613,(R Z4496 u36 36),(R (R Z5549 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5732 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1698 65),(R u63 (R u57 Z3031 57) 63),(R Z5019 u124 124)⟩,⟨⟨(R Z514 u12 12),Z5998,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1986 7),Z3517,(R Z5310 u124 124)⟩,⟨⟨(R Z808 u96 96),Z6424,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u126 Z2377 126),(R Z4284 u90 90),(R (R Z5437 u91 91) u96 96)⟩,⟨⟨Z1103,Z6900,Z1103,Z1103⟩,Z2677,(R Z4563 u48 48),(R (R Z5593 u36 36) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5643 u96 96) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1202,(R (R Z7059 u31 31) u95 95),Z1202,Z1202⟩,(R u63 Z2836 63),Z4640⟩,⟨⟨(R u71 Z320 71),(R Z5777 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1761,(R u126 Z3208 126),(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R Z646 u93 93),(R Z6084 u104 104),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2083,Z3794,(R (R Z5353 u36 36) u90 90)⟩,⟨⟨(R u84 Z894 84),(R Z6516 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z2501 u104 104),(R (R Z4376 u36 36) u93 93),(R (R Z5475 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5670 u36 36) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7510 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2930 u104 104) u116 116),(R Z4921 u90 90)⟩,⟨⟨(R u71 Z362 71),(R Z5817 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1870 u104 104) u116 116),Z3352,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨Z701,Z6264,Z701,Z701⟩,Z2164,(R Z4088 u107 107),(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u84 Z1002 84),Z6652,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2563,(R Z4440 u96 96),(R (R (R Z5517 u93 93) u96 96) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5695 u36 36),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2962 121),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z446,(R Z5855 u124 124),Z446,Z446⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3427,(R Z5266 u124 124)⟩,⟨⟨(R u71 Z749 71),Z6348,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2289 u107 107) u124 124),Z4232,(R Z5409 u90 90)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z6718,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,Z2630,(R (R Z4506 u36 36) u124 124),(R (R Z5564 u93 93) u124 124)⟩⟩,⟨⟨⟨Z267,Z5744,Z267,Z267⟩,Z1729,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z6010 u104 104),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,(R u7 Z1993 7),Z3547,(R (R (R Z5318 u90 90) u91 91) u107 107)⟩,⟨⟨(R u1 Z823 1),Z6440,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u126 Z2386 126),(R Z4296 u90 90),(R (R (R Z5445 u36 36) u91 91) u107 107)⟩,⟨⟨Z1123,Z6926,Z1123,Z1123⟩,Z2732,(R Z4576 u117 117),(R Z5611 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5648 u96 96) u117 117) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1221 84),(R (R Z7073 u31 31) u95 95),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z4660 u48 48) u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z5786 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1787 u36 36),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z652,(R (R Z6136 u31 31) u95 95),Z652,Z652⟩,(R u57 Z2095 57),Z3854,(R (R Z5358 u36 36) u90 90)⟩,⟨⟨Z909,(R (R Z6576 u31 31) u95 95),Z909,Z909⟩,(R Z2505 u104 104),(R (R Z4396 u48 48) u93 93),(R (R Z5486 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5680 u36 36) u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z7637,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,(R u57 Z2947 57),(R Z4930 u48 48)⟩,⟨⟨(R u1 Z389 1),(R Z5826 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1879,Z3359,(R Z5250 u36 36)⟩,⟨⟨Z705,(R Z6286 u116 116),Z705,Z705⟩,Z2185,(R Z4108 u117 117),(R (R Z5387 u90 90) u107 107)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z6666 u116 116),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4460 u96 96),(R (R Z5526 u36 36) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z5700 u36 36) u124 124),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R u1 Z1674 1),(R u126 (R u121 Z2997 121) 126),(R (R Z4995 u36 36) u48 48)⟩,⟨⟨(R u76 Z467 76),(R (R Z5864 u117 117) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1972 u104 104),Z3471,(R Z5275 u124 124)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z6368 u31 31) u95 95),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4248 u124 124),(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z1076,Z6764,Z1076,Z1076⟩,(R Z2661 u116 116),Z4536,(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨Z290,(R Z5755 u107 107),Z290,Z290⟩,Z1744,(R u126 Z3195 126),(R Z5036 u48 48)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z6026,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,(R u71 Z2016 71),Z3644,(R (R (R Z5327 u90 90) u93 93) u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z6460 u31 31) u95 95),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u126 Z2393 126),(R (R Z4307 u90 90) u124 124),(R (R (R Z5450 u36 36) u91 91) u117 117)⟩,⟨⟨Z1127,Z6940,Z1127,Z1127⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4584 u124 124),(R (R (R Z5618 u48 48) u96 96) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16476 ok16476)
