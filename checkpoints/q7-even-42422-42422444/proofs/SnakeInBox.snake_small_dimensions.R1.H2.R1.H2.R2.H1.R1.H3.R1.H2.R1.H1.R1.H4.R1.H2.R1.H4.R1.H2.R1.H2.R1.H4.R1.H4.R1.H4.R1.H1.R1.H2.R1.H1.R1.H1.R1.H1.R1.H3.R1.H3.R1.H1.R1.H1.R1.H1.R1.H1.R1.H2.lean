import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28047 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918834388870463542) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 8855401024664405458996) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707800064226900869260) (lf 1130507971080994852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 1663115) (lf 116554944118795) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 136347495727162) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 1130534363923857512) (lf 122610110881943) (lf 122610110881943)) (lf 3211529)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 9150666041026793046100) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709890961617) (lf 8191264172823892541452) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 18143888236565) (lf 1116985074618548264) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570650179) (lf 137998104789004) (lf 5570650179) (lf 5570650179)) (node (lf 61030076801099) (lf 7453340383171314171946) (lf 61030076801099) (lf 61030076801099)) (lf 3506557))) (node (node (node (lf 1204359) (lf 117653516009483) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 112162400469046) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 138004682096678) (lf 62128917192781) (lf 62128917192781)) (lf 974935)) (node (node (lf 7527046286980976582794) (lf 131950724382810) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 14227898452) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043093) (lf 7453376393276635529224) (lf 136903762043093) (lf 136903762043093)) (lf 3162391)) (node (node (lf 12147925125) (lf 1116978477548732444) (lf 12147925125) (lf 12147925125)) (node (lf 1405189058061565992) (lf 126450951569498) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 13134604255219359170628) (lf 8191093041535610290198) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3359067)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 1130496974890811412) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960551) (lf 8560226103384309628990) (lf 7449960551) (lf 7449960551)) (lf 1035913685531148316))) (node (node (node (lf 2483200005) (lf 14228217940) (lf 2483200005) (lf 2483200005)) (node (lf 127554691563656) (lf 963870382929657910) (lf 127554691563656) (lf 127554691563656)) (node (lf 5839167571) (lf 1130514568956166192) (lf 5839167571) (lf 5839167571)) (lf 136905708437736)) (node (node (lf 86871083401350) (lf 131948912394251) (lf 86871083401350) (lf 86871083401350)) (node (lf 1080961228892078224) (lf 16107044954) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12765570287405265141786) (lf 7969660049559096819724) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 14429708439) (lf 819747498272145448) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 137998105485324) (lf 4094074925) (lf 4094074925)) (node (lf 128108608643271) (lf 7231979445490303877146) (lf 128108608643271) (lf 128108608643271)) (lf 3408231)) (node (node (lf 6509830173) (lf 1080958476085968940) (lf 6509830173) (lf 6509830173)) (node (lf 126458200121478) (lf 1130525562327777302) (lf 126458200121478) (lf 126458200121478)) (node (lf 1657386792259289136) (lf 8781695136252470034526) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 94567328596012))) (node (node (node (lf 1122313) (lf 16107044875) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 819258) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 1130534361507938372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 210014103650366)) (node (node (lf 14026940553) (lf 8486313007608072929308) (lf 14026940553) (lf 14026940553)) (node (lf 3557187605) (lf 1080976068271964236) (lf 3557187605) (lf 3557187605)) (node (lf 123710025162911) (lf 765688905285763084) (lf 123710025162911) (lf 123710025162911)) (lf 3277113)) (node (node (lf 32437673631771) (lf 8265096200508301541416) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819284126) (lf 137997836402696) (lf 12819284126) (lf 12819284126)) (node (lf 66528037642343) (lf 8781505953182282924068) (lf 66528037642343) (lf 66528037642343)) (lf 3391859)) (node (node (lf 29140078370853) (lf 12080463924) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624688778) (lf 1130534358689366042) (lf 13624688778) (lf 13624688778)) (lf 811091) (lf 12080734260)))) (node (node (node (node (lf 155659) (lf 1008906381418037302) (lf 155659) (lf 155659)) (node (lf 10847144912192706764834) (lf 8855446060660679245876) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5436465227) (lf 1130525563267301412) (lf 5436465227) (lf 5436465227)) (lf 958565)) (node (node (lf 80999653353768227677749252) (lf 117657073123414) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 131948912394298) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191327264458147414166) (lf 7453160220494521352200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 46732801122323) (lf 10469802012) (lf 46732801122323) (lf 46732801122323)) (node (lf 135252212596886) (lf 8486511197877514797142) (lf 135252212596886) (lf 135252212596886)) (node (lf 123709958062288) (lf 693635709025861652) (lf 123709958062288) (lf 123709958062288)) (lf 3178833)) (node (node (lf 10478020867438799962124) (lf 8486313016404165951532) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 1130500272888872972) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 7674728333653995716650) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408255))) (node (node (node (lf 1335435) (lf 123154631229498) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 123157516910646) (lf 2751766537) (lf 2751766537)) (node (lf 101553901350691461298487312) (lf 1130511270018580522) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130791)) (node (node (lf 647185) (lf 123154631262304) (lf 647185) (lf 647185)) (node (lf 7583703087) (lf 136353669906516) (lf 7583703087) (lf 7583703087)) (node (lf 16711885015) (lf 5534689831825006821388) (lf 16711885015) (lf 16711885015)) (lf 3326231)) (node (node (lf 117108525670533) (lf 6641602578033813061672) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1080987063388242016) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 8781695096670051434518) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 6375596059) (lf 954857685714108460) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 1130517865612050452) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110620845065368920025317422) (lf 8781650082664010203198) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 819747500486737960))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 9150593966940080570422) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151171) (lf 1130534360165761072) (lf 5839151171) (lf 5839151171)) (lf 25502318652)) (node (node (lf 3288473613) (lf 756690503197851676) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 5682272791614206427148) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 112161460944936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341815) (lf 138000118751274) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526599) (lf 7674728324857902694426) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)) (node (node (lf 2885984291) (lf 819754095341912116) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 1130493676758532122) (lf 58829040083011) (lf 58829040083011)) (lf 132507191877809) (lf 1008900880973791243))) (node (node (node (lf 145138219352073) (lf 16644137080) (lf 145138219352073) (lf 145138219352073)) (node (lf 24741897609229) (lf 112156226453562) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1130531063107223622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227907)) (node (node (lf 1543675923) (lf 819740897981153308) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 8265105231896812109908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123160269340830) (lf 8560027917512914272268) (lf 123160269340830) (lf 123160269340830)) (lf 3506491)) (node (node (lf 50031738724379) (lf 8265105207707556298792) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 1130512367248523272) (lf 516129) (lf 516129)) (node (lf 62129454227497) (lf 1071950177184858150) (lf 62129454227497) (lf 62129454227497)) (lf 3408249)) (node (node (lf 88253503491431971867082756) (lf 7896125296833490157620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 138000520839200) (lf 42336231399437) (lf 42336231399437)) (lf 2023669) (lf 98965375369268)))) (node (node (node (node (lf 548883) (lf 1080963973643681803) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 12214288438) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 138000520839206) (lf 5302214727) (lf 5302214727)) (lf 2007253)) (node (node (lf 112710479126669) (lf 123154631229530) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 123158993305676) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 855758700152143880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 10182836931262867980292) (lf 136349911810076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120623157) (lf 1080981565830103126) (lf 8120623157) (lf 8120623157)) (node (lf 7181475939) (lf 765693303332274196) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 86321998758028) (lf 11543199788) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1130514566540247052) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 7969849220534656024624) (lf 16175177901) (lf 16175177901)) (lf 3539327))) (node (node (node (lf 1597603) (lf 9060565050) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 131953610063926) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085556881) (lf 1130522265135022122) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943)) (node (node (lf 647199) (lf 1080987065200279648) (lf 647199) (lf 647199)) (node (lf 7583703081) (lf 126458199326806) (lf 7583703081) (lf 7583703081)) (node (lf 16711950553) (lf 666609713215078412) (lf 16711950553) (lf 16711950553)) (lf 3522845)) (node (node (lf 1237015) (lf 9150359772062875484200) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 9150666047623862812768) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 57731273252903) (lf 882790193923620890) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 86441664369572614550798358) (lf 1035922479141044268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 1130493676490096662) (lf 1630279) (lf 1630279)) (node (lf 16108085478) (lf 8560199086184591867974) (lf 16108085478) (lf 16108085478)) (lf 11275427880))) (node (node (node (lf 13221601413) (lf 1138788) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 9150620988537844842550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 1130514569895690302) (lf 14295916739) (lf 14295916739)) (lf 137455329968348)) (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 16107044964) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034775) (lf 693631310979350540) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 14563844233) (lf 123156577386536) (lf 14563844233) (lf 14563844233)) (node (lf 516151) (lf 138002266234954) (lf 516151) (lf 516151)) (node (lf 1071984270166999238) (lf 855777391849848864) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3285391)) (node (node (lf 11476967587) (lf 1116991671687921716) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 855768599447978010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1085498367919390896) (lf 1080958476085461003))) (node (node (node (lf 1138699) (lf 1008918476045942860) (lf 1138699) (lf 1138699)) (node (lf 11068316684945203691532) (lf 1117009263874179130) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1761367) (lf 1130531063375659082) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 3422773267) (lf 8486322014807327686684) (lf 3422773267) (lf 3422773267)) (node (lf 134152566636692) (lf 1117009263874228308) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332690018337) (lf 7453250294686092181516) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 92365688356904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 401441) (lf 1130525561388253192) (lf 401441) (lf 401441)) (node (lf 132506789404841) (lf 1044939574134423590) (lf 132506789404841) (lf 132506789404841)) (lf 3506553)) (node (node (lf 95119098552453) (lf 9150503893848021368884) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 138002265882656) (lf 114912724082885) (lf 114912724082885)) (lf 2056439) (lf 98965375500340)))) (node (node (node (node (lf 1204357) (lf 475147) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1035927976698921014) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 138002265882662) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 112711552966797) (lf 126453166162010) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 131955086458956) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 7010528434717234380808) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 117110136283283) (lf 1035913683048022044) (lf 117110136283283) (lf 117110136283283)) (node (lf 434217) (lf 9150666042126304673878) (lf 434217) (lf 434217)) (node (lf 15504007363) (lf 7969849205141493235732) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 120956816359564) (lf 1116987273641410604) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 8560172060188781084734) (lf 62129856929895) (lf 62129856929895)) (lf 85767946993675))) (node (node (node (lf 1409359877) (lf 136348770959418) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 918834386655871030) (lf 128104447385737) (lf 128104447385737)) (node (lf 123159329734800) (lf 1130534359763107882) (lf 123159329734800) (lf 123159329734800)) (lf 8121147481)) (node (node (lf 1187975) (lf 131948912345099) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 15033172058) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277089)) (node (node (lf 1252047979033116695) (lf 100066832859176) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124061) (lf 1117024657037197412) (lf 4094124061) (lf 4094124061)) (node (lf 61029808136231) (lf 7453250302382673575962) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511682) (lf 1130507970141470742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856716849) (lf 8781695125257353756746) (lf 62129856716849) (lf 62129856716849)) (lf 1116985075893731368))) (node (node (node (lf 7231862348606289805445) (lf 1106026) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569476931722) (lf 14227767354) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1130531062570352702) (lf 1744981) (lf 1744981)) (lf 7449862207)) (node (node (lf 9731940489) (lf 9150359765465805717532) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 6376087639) (lf 7305604284502109274124) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 118757323341960) (lf 131952670539816) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819284126) (lf 1130485978969063432) (lf 12819284126) (lf 12819284126)) (node (lf 1908841) (lf 8560054952304818077732) (lf 1908841) (lf 1908841)) (lf 3441009)) (node (node (lf 15235113123) (lf 12080332852) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1130514567479771162) (lf 13691871426) (lf 13691871426)) (lf 958547) (lf 98959939239947))) (node (node (node (lf 614411) (lf 1080976070084001868) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 126450683035706) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151174) (lf 1130534362313244752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023)) (node (node (lf 10403111059) (lf 85767947239452) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 116555346903124) (lf 4228309015) (lf 4228309015)) (node (lf 1585320401457315872) (lf 7453277316283856453644) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211591)) (node (node (lf 86871888846986) (lf 1035920280117870632) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664621465768) (lf 1071967769371164710) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391869)) (node (node (lf 810740302977712260) (lf 8486457135990288580660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724033677) (lf 138004682096672) (lf 114912724033677) (lf 114912724033677)) (lf 2056419) (lf 100059450884107))))) (node (node (node (node (node (lf 155653) (lf 954863185889493046) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 9150548929844295155764) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132620) (lf 1130512369127571492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 1155085) (lf 116555346771979) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 126450951569466) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 5460866824533992112136) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465887019158) (lf 117654455795798) (lf 104465887019158) (lf 104465887019158)) (node (lf 1013431976714764496) (lf 8781559983183671934988) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195211)) (node (node (lf 18143888236557) (lf 9150666016837537234984) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 1130493675819008012) (lf 6644392003) (lf 6644392003)) (node (lf 61030076604459) (lf 7674701312056231444522) (lf 61030076604459) (lf 61030076604459)) (lf 3539325))) (node (node (node (lf 1335431) (lf 9060433978) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 1130500274902138922) (lf 53331750395921) (lf 53331750395921)) (lf 974903)) (node (node (lf 7527046286980775231620) (lf 136347495645195) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (node (lf 14564384981) (lf 8191246156226359771144) (lf 14564384981) (lf 14564384981)) (lf 3227927)) (node (node (lf 14295408773) (lf 1035913683316555804) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399003) (lf 1080990361923141722) (lf 34638710399003) (lf 34638710399003)) (node (lf 13134604255219359170596) (lf 8191210135125922136086) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391835)) (node (node (lf 6375612447) (lf 11543543852) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1130500273425743892) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833871) (lf 8781587032269226901566) (lf 61030076833871) (lf 61030076833871)) (lf 1116978478823964700))) (node (node (node (lf 4630814725) (lf 14362402902) (lf 4630814725) (lf 4630814725)) (node (lf 127555161366664) (lf 1008906378532306998) (lf 127555161366664) (lf 127555161366664)) (node (lf 6107603027) (lf 1130517867491098672) (lf 6107603027) (lf 6107603027)) (lf 136905708437720)) (node (node (lf 1187857) (lf 131950724382826) (lf 1187857) (lf 1187857)) (node (lf 131953275011216) (lf 16643981402) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101305045) (lf 8191020978444014092300) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 14429905047) (lf 11274764328) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 137998776573974) (lf 4094074909) (lf 4094074909)) (node (lf 135805726957799) (lf 7305766421785276301338) (lf 135805726957799) (lf 135805726957799)) (lf 3424615)) (node (node (lf 10625756950164884652048) (lf 1116987273641803820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035945575395639430) (lf 1130531059885998102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107217) (lf 11543085067))) (node (node (node (lf 1188972292932182020) (lf 16107266160) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 26941055131685) (lf 15435874362) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 1130514570432561222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162371)) (node (node (lf 14027202705) (lf 810733701947621404) (lf 14027202705) (lf 14027202705)) (node (lf 4094074917) (lf 9150621000632472748108) (lf 4094074917) (lf 4094074917)) (node (lf 15034212566) (lf 855760899175350284) (lf 15034212566) (lf 15034212566)) (lf 3359035)) (node (node (lf 50029859676187) (lf 954855486690852904) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 1130496974085505032) (lf 516157) (lf 516157)) (node (lf 62129454243881) (lf 8191291207615796346916) (lf 62129454243881) (lf 62129454243881)) (lf 3424627)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 137999715434528) (lf 1679437) (lf 1679437)) (lf 811059) (lf 918833289358835764)))) (node (node (node (node (lf 286731) (lf 100064887078966) (lf 286731) (lf 286731)) (node (lf 10847144912193109426215) (lf 9150593965840568942644) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436465223) (lf 1130531060825522212) (lf 5436465223) (lf 5436465223)) (lf 958549)) (node (node (lf 81000833945388945089052676) (lf 1035945568885194763) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 136347495776314) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 7305604282303086018568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 46731190509573) (lf 126454307012636) (lf 46731190509573) (lf 46731190509573)) (node (lf 135252682399894) (lf 8855446079352376918102) (lf 135252682399894) (lf 135252682399894)) (node (lf 123709823844560) (lf 6272586620770541846548) (lf 123709823844560) (lf 123709823844560)) (lf 3244369)) (node (node (lf 10478020867438799912972) (lf 9150395803058917769260) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235326147) (lf 855760902866583564) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 8781541985277836836906) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441023))) (node (node (node (lf 1597579) (lf 6711361547) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 12214632502) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771728) (lf 1130512369530224682) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16712130775)) (node (node (lf 253963) (lf 1035951068926492768) (lf 253963) (lf 253963)) (node (lf 3288703017) (lf 14362034262) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930389) (lf 5682263784414951669772) (lf 136904298930389) (lf 136904298930389)) (lf 3195163)) (node (node (lf 117110136348821) (lf 774711498777133096) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 9150621011627589025888) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273482311) (lf 84664945737754) (lf 57731273482311) (lf 57731273482311)) (lf 3318163)) (node (node (lf 4228112407) (lf 9150539918246993887276) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 1130534358286712852) (lf 112163408068740) (lf 112163408068740)) (node (lf 16108085478) (lf 8781695118660283990078) (lf 16108085478) (lf 16108085478)) (lf 92362869374987))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 100062672486454) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1130511271360757822) (lf 5839151123) (lf 5839151123)) (lf 2056429)) (node (node (lf 5435957261) (lf 92369446043676) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 6272568601973985820684) (lf 14832803997) (lf 14832803997)) (lf 3162411)) (node (node (lf 10134659209) (lf 116559507521576) (lf 10134659209) (lf 10134659209)) (node (lf 4228341807) (lf 138000521404464) (lf 4228341807) (lf 4228341807)) (node (lf 135805726941383) (lf 8781541976481743814682) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)) (node (node (lf 2886000675) (lf 12080070708) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 137999044362266) (lf 58829979623499) (lf 58829979623499)) (lf 132506789224625) (lf 94564711235595))) (node (node (node (lf 11342520453) (lf 112156226453515) (lf 11342520453) (lf 11342520453)) (node (lf 26941055082509) (lf 1035940071326974010) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 1130534361642156102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3252619)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751396) (lf 8855401042256591503444) (lf 134152566751396) (lf 134152566751396)) (node (lf 14967029918) (lf 909804095509151756) (lf 14967029918) (lf 14967029918)) (lf 3522875)) (node (node (lf 50031738740763) (lf 963862685945610280) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228259873) (lf 1130514566271811592) (lf 4228259873) (lf 4228259873)) (node (lf 66527500738601) (lf 882809985133166630) (lf 66527500738601) (lf 66527500738601)) (lf 3424633)) (node (node (lf 95119098552483) (lf 8265060178308352278580) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 138001460477984) (lf 44535388872717) (lf 44535388872717)) (lf 2056437) (lf 1008905281906409524)))) (node (node (node (node (lf 548899) (lf 1080963975456096310) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 918834384642457654) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 138001460477990) (lf 6375989323) (lf 6375989323)) (lf 2007221)) (node (node (lf 112711552868493) (lf 6711623691) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 13691027532) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 891787497707978760) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 12147925139) (lf 8265096193911231774748) (lf 12147925139) (lf 12147925139)) (node (lf 450601) (lf 1117010363385938006) (lf 450601) (lf 450601)) (node (lf 7181492323) (lf 855765297221861396) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 120956816408724) (lf 94564040261676) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161633475) (lf 1130517865075179532) (lf 14161633475) (lf 14161633475)) (node (lf 15906480301) (lf 8560262124484747264048) (lf 15906480301) (lf 15906480301)) (lf 819740897712504843))) (node (node (node (lf 7158066364012550996100) (lf 7114014731) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 136351656640566) (lf 7046766601) (lf 7046766601)) (node (lf 132505178579089) (lf 1130525563669954602) (lf 132505178579089) (lf 132505178579089)) (lf 16577650871)) (node (node (lf 647215) (lf 1117015860944044043) (lf 647215) (lf 647215)) (node (lf 7583703057) (lf 14362165334) (lf 7583703057) (lf 7583703057)) (node (lf 1117015867454570708) (lf 6272559594774731063308) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522847)) (node (node (lf 1252030385236402194) (lf 98967321215016) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 499771) (lf 1080990361923141732) (lf 499771) (lf 499771)) (node (lf 61029808365607) (lf 8191093043734633545754) (lf 61029808365607) (lf 61029808365607)) (lf 3514795)) (node (node (lf 10671579287) (lf 1116987273641672748) (lf 10671579287) (lf 10671579287)) (node (lf 1468220762757849154) (lf 137998775926806) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1958118) (lf 8781560015069509140550) (lf 1958118) (lf 1958118)) (lf 963862688562855976))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1080963973644107830) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1130517868430622782) (lf 14295916691) (lf 14295916691)) (lf 7986864223)) (node (node (lf 3288604689) (lf 774704901707366428) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 16643981412) (lf 12282405043) (lf 12282405043)) (node (lf 6510338139) (lf 6272586616372495335436) (lf 6510338139) (lf 6510338139)) (lf 3375405)) (node (node (lf 10067542152) (lf 11275108392) (lf 10067542152) (lf 10067542152)) (node (lf 516127) (lf 138003608412254) (lf 516127) (lf 516127)) (node (lf 1108013067185963206) (lf 855774093314932772) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3342703)) (node (node (lf 12013838499) (lf 112162266251316) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130507970409906202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1085498367650955440) (lf 1116987274916986924))) (node (node (node (lf 106507) (lf 112156897542155) (lf 106507) (lf 106507)) (node (lf 11068316686594672459788) (lf 117653784674362) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232775721031) (lf 1130534361910591562) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 5570256915) (lf 819740901202378780) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 8855446078252865290324) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 8191120057635816423436) (lf 53332689952801) (lf 53332689952801)) (lf 3178821)) (node (node (lf 85232590957989897477251082) (lf 92366091010088) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441185969645944864) (lf 1130531058946473992) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 136904835915945) (lf 936856480001851430) (lf 136904835915945) (lf 136904835915945)) (lf 3187075)) (node (node (lf 99517145063557) (lf 7896161325630509187124) (lf 99517145063557) (lf 99517145063557)) (node (lf 121510062301387) (lf 138002668584992) (lf 121510062301387) (lf 121510062301387)) (lf 2023651) (lf 1080962875944468532)))) (node (node (node (node (lf 1335429) (lf 1138746) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 100062672142390) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 138002668584998) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 6346382602072256233604) (lf 7114276875) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 136353133035596) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 7453340364479616499720) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 10537312389) (lf 85769021243420) (lf 10537312389) (lf 10537312389)) (node (lf 991285) (lf 1035951066443415642) (lf 991285) (lf 991285)) (node (lf 15504007331) (lf 7674755343157132083220) (lf 15504007331) (lf 15504007331)) (lf 3424599)) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 1130488178797658132) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584211051) (lf 8781532989073698357310) (lf 7584211051) (lf 7584211051)) (lf 1008892087766876188))) (node (node (node (lf 2483101701) (lf 13690830859) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 8265096208204882935862) (lf 128104984289417) (lf 128104984289417)) (node (lf 131955422757008) (lf 1130507971886301232) (lf 131955422757008) (lf 131955422757008)) (lf 8121032793)) (node (node (lf 1302673) (lf 136348770959460) (lf 1302673) (lf 1302673)) (node (lf 132503030800529) (lf 819290) (lf 132503030800529) (lf 132503030800529)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178789)) (node (node (lf 10256777044239291965458) (lf 7527091329569755938856) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 499765) (lf 1117019159479009382) (lf 499765) (lf 499765)) (node (lf 108203214782563847118798918) (lf 7674611231267590848538) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 14966579351) (lf 1116987273641754668) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 1130512368188047382) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454063665) (lf 8560289163674697580624) (lf 62129454063665) (lf 62129454063665)) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 868363) (lf 1122439) (lf 1122439)) (node (lf 11544125578) (lf 14362001466) (lf 11544125578) (lf 11544125578)) (node (lf 46734814781461) (lf 1130534361105285182) (lf 46734814781461) (lf 46734814781461)) (lf 210014640652382)) (node (node (lf 11879456909) (lf 810733698726395932) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 16107044970) (lf 12282388627) (lf 12282388627)) (node (lf 6376087631) (lf 7453178237092054122508) (lf 6376087631) (lf 6376087631)) (lf 3244337)) (node (node (lf 14496743560) (lf 136350717116456) (lf 14496743560) (lf 14496743560)) (node (lf 1564854) (lf 1130488177992351752) (lf 1564854) (lf 1564854)) (node (lf 62129454243941) (lf 8560081973902582349860) (lf 62129454243941) (lf 62129454243941)) (lf 3457393)) (node (node (lf 1017911383730454691) (lf 123157382692916) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 112163810721930) (lf 1130517866014703642) (lf 112163810721930) (lf 112163810721930)) (lf 974947) (lf 98965375107124))) (node (node (node (lf 1155211) (lf 1117004867103031372) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 7114276922) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130531064717836382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 12013723795) (lf 85769020981276) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 1080980466318475348) (lf 3691307031) (lf 3691307031)) (node (lf 1585320401457250336) (lf 8560081960708442816524) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 85772310036618) (lf 1080956277062664232) (lf 85772310036618) (lf 85772310036618)) (node (lf 5570601027) (lf 1130484879725854732) (lf 5570601027) (lf 5570601027)) (node (lf 131957033582760) (lf 1071984262045827110) (lf 131957033582760) (lf 131957033582760)) (lf 3416479)) (node (node (lf 810742502000967812) (lf 8855392017465150701620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323533) (lf 137999715450916) (lf 130306155323533) (lf 130306155323533)) (lf 2056403) (lf 100064886734902))))) (node (node (node (node (node (lf 286725) (lf 100061598367755) (lf 286725) (lf 286725)) (node (lf 10846928735012546469922) (lf 1008905279289163828) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8707854107422429315212) (lf 1130514568150859812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056518695862450)) (node (node (lf 24740152582149) (lf 1117009265149542484) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739076749) (lf 1080990361923141690) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 5682227753418909384712) (lf 122609976631495) (lf 122609976631495)) (lf 3260681)) (node (node (lf 1220629) (lf 10469720092) (lf 1220629) (lf 1220629)) (node (lf 135252682399922) (lf 1035945568885227606) (lf 135252682399922) (lf 135252682399922)) (node (lf 123709958095064) (lf 8560289126291302236172) (lf 123709958095064) (lf 123709958095064)) (lf 3375437)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 137998104838156) (lf 13356277955) (lf 13356277955)) (node (lf 58830516477995) (lf 8191210146121038413866) (lf 58830516477995) (lf 58830516477995)) (lf 3359103))) (node (node (node (lf 1597575) (lf 6040272907) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 117659958689846) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632502292496) (lf 855777395541000234) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798679)) (node (node (lf 139275) (lf 136348770959450) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 14227947604) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 8781541966586139164680) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 14295670933) (lf 9150620974244193681436) (lf 14295670933) (lf 14295670933)) (node (lf 33539064422427) (lf 131948912394330) (lf 33539064422427) (lf 33539064422427)) (node (lf 13134604253569890156580) (lf 8560145016600784257046) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473755)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 855765300913094676) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960527) (lf 8191327250706466537534) (lf 7449960527) (lf 7449960527)) (lf 774711504212951080))) (node (node (node (lf 9463472261) (lf 1138778) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915941000) (lf 1035927976699183158) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5704933395) (lf 1130525564072607792) (lf 5704933395) (lf 5704933395)) (lf 1121531563521933528)) (node (node (lf 1140957193) (lf 136348770959466) (lf 1140957193) (lf 1140957193)) (node (lf 131953274978448) (lf 15033204832) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101305037) (lf 8559955859918876213260) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 118209782145171) (lf 92365688094760) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 137999045009434) (lf 4094009373) (lf 4094009373)) (node (lf 131407277777095) (lf 7969849208440028119066) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 1335331) (lf 9150666019036560490540) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (lf 132507192074449) (lf 11543863340))) (node (node (node (lf 145136608681988) (lf 16644104312) (lf 145136608681988) (lf 145136608681988)) (node (lf 33538393350187) (lf 16107044922) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486509076) (lf 1130517868967493702) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3187075)) (node (node (lf 936845489248239752) (lf 8855247889082935050268) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094074901) (lf 1117004865827848268) (lf 4094074901) (lf 4094074901)) (node (lf 123160269340830) (lf 882782497342226444) (lf 123160269340830) (lf 123160269340830)) (lf 3391803)) (node (node (lf 32437539397651) (lf 954855487093506088) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228358193) (lf 1130500272620437512) (lf 4228358193) (lf 4228358193)) (node (lf 66527500754985) (lf 8560289139485441769508) (lf 66527500754985) (lf 66527500754985)) (lf 3252619)) (node (node (lf 55528894308389) (lf 136351522422836) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 16844636192) (lf 44535388921925) (lf 44535388921925)) (lf 679987) (lf 954862086377865268)))) (node (node (node (node (lf 548875) (lf 1035927979182309430) (lf 548875) (lf 548875)) (node (lf 10847144912193109418018) (lf 9150620987438333214772) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6376005711) (lf 1130534359360454692) (lf 6376005711) (lf 6376005711)) (lf 958517)) (node (node (lf 81000834017446539126980612) (lf 117654858416139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 1117024657037197370) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 891787497707929608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 46732801187861) (lf 10469851164) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 9150593984532266614870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1859683) (lf 7010456383720266088468) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1130507969470382092) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 7969903260431649685546) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473791))) (node (node (node (lf 1335443) (lf 9328951354) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 126456051843126) (lf 3288670217) (lf 3288670217)) (node (lf 12396716473473078755344) (lf 1130514568553513002) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16712130743)) (node (node (lf 385035) (lf 123152416636939) (lf 385035) (lf 385035)) (node (lf 3288702993) (lf 123159664394326) (lf 3288702993) (lf 3288702993)) (node (lf 15101272277) (lf 666609712812425228) (lf 15101272277) (lf 15101272277)) (lf 3244315)) (node (node (lf 117110136283269) (lf 7822194198753371848744) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455804051498) (lf 1080987063388291168) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 61029942616135) (lf 765696601867157530) (lf 61029942616135) (lf 61029942616135)) (lf 3408225)) (node (node (lf 6375596055) (lf 963864885371519020) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 1130488178931875862) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108085478) (lf 7969930296323065118788) (lf 16108085478) (lf 16108085478)) (lf 92368305340456))) (node (node (node (lf 10000375941) (lf 1106020) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 1035927976967716918) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586579) (lf 1130512370872401982) (lf 6107586579) (lf 6107586579)) (lf 2056413)) (node (node (lf 2214731785) (lf 8264898035527627112476) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 15435874404) (lf 3959873587) (lf 3959873587)) (node (lf 14832738461) (lf 7453160222693544607756) (lf 14832738461) (lf 14832738461)) (lf 3195179)) (node (node (lf 14563860629) (lf 117659019165736) (lf 14563860629) (lf 14563860629)) (node (lf 516155) (lf 138001460928574) (lf 516155) (lf 516155)) (node (lf 9076870068535266394310) (lf 7969903251635556663322) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)) (node (node (lf 3422904355) (lf 954862082686664756) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 1130496975293464602) (lf 58829979639883) (lf 58829979639883)) (lf 1085498367919587536) (lf 1035922481624170540))) (node (node (node (lf 11342585993) (lf 112159514902604) (lf 11342585993) (lf 11342585993)) (node (lf 11068316686594672508964) (lf 112157300195386) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9003002017000365523092) (lf 1130517869235929162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 1812127763) (lf 7527091322972686172188) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751380) (lf 9150548947436481200212) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 7010528436916257636364) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 50031738707987) (lf 963862686348263464) (lf 50031738707987) (lf 50031738707987)) (node (lf 499761) (lf 1130517864806744072) (lf 499761) (lf 499761)) (node (lf 66528037642281) (lf 972881979022753830) (lf 66528037642281) (lf 66528037642281)) (lf 3449251)) (node (node (lf 99517145063587) (lf 8486421107193269551156) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495239061920104460) (lf 138001863180320) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007267) (lf 98965375451188)))) (node (node (node (node (lf 9518817198302440800260) (lf 1116992771199516683) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 22542605918217) (lf 100061598400566) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 138001863180326) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 95118293049477) (lf 9328951386) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 126457528238156) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 909801896485896200) (lf 53332287348821) (lf 53332287348821)) (lf 3211535)) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 991287) (lf 9150621006130030886998) (lf 991287) (lf 991287)) (node (lf 6913024067) (lf 882786895388737556) (lf 6913024067) (lf 6913024067)) (lf 3490133)) (node (node (lf 120956816408716) (lf 1008900880973905964) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 1130525561656688652) (lf 15235375299) (lf 15235375299)) (node (lf 131957301805228) (lf 8781695110963702595632) (lf 131957301805228) (lf 131957301805228)) (lf 10470088732))) (node (node (node (lf 1089541) (lf 9329000506) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 918834385582129206) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353681) (lf 1130531061228175402) (lf 132506252353681) (lf 132506252353681)) (lf 2039929)) (node (node (lf 9961593105864873607178) (lf 7114358795) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91882494582086001678942224) (lf 131955757547606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909840411) (lf 6493920523659648335884) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 1252047977422446610) (lf 8264952085320225423400) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4094124085) (lf 1117019159478976612) (lf 4094124085) (lf 4094124085)) (node (lf 56631493189671) (lf 855768595756793882) (lf 56631493189671) (lf 56631493189671)) (lf 3375461)) (node (node (lf 12819095707) (lf 1008900881242652716) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558850871362) (lf 1130496975025029142) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1974385) (lf 8781695123058330501190) (lf 1974385) (lf 1974385)) (lf 92368305602600))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1116992771199942710) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 1130522266477199422) (lf 14430134467) (lf 14430134467)) (lf 7986864191)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 15435907174) (lf 12148170915) (lf 12148170915)) (node (lf 6510338135) (lf 7010456379322219577356) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 118757323341960) (lf 126455112319016) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228341815) (lf 138004682154094) (lf 4228341815) (lf 4228341815)) (node (lf 1108016365787996358) (lf 999889283538272292) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3375473)) (node (node (lf 15235063971) (lf 116560312827956) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1130511268944838682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1085497268139327664) (lf 819754091852234763))) (node (node (node (lf 221195) (lf 112159514984524) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1117010363385823290) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1130525566220091472) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 10134659219) (lf 10469457948) (lf 10134659219) (lf 10134659219)) (node (lf 3691405351) (lf 9150593983432754987092) (lf 3691405351) (lf 3691405351)) (node (lf 53332287299617) (lf 8560054939110678544396) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 85232590957989897410068490) (lf 1008898682219397160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 909835981346619430) (lf 136905372803241) (lf 136905372803241)) (lf 3219847)) (node (node (lf 810742502202319010) (lf 8265096207105371308084) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912724082829) (lf 138003608223776) (lf 114912724082829) (lf 114912724082829)) (lf 2023635) (lf 1116991671687872523)))) (node (node (node (node (lf 1597573) (lf 112155286781963) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 1080963973643714614) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 138003608223782) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 7526974222789667537028) (lf 9329000538) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (node (lf 1549304248956297302) (lf 7969849198544423469064) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3326223)) (node (node (lf 12147990677) (lf 9150593952646429409308) (lf 12147990677) (lf 12147990677)) (node (lf 8120606761) (lf 1117015860944044122) (lf 8120606761) (lf 8120606761)) (node (lf 57731139264581) (lf 8560289130689348747284) (lf 57731139264581) (lf 57731139264581)) (lf 3490135)) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 137998641659924) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 8191246185913173721150) (lf 7584211047) (lf 7584211047)) (lf 85768618082315))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 96768365985928) (lf 954863183272247350) (lf 96768365985928) (lf 96768365985928)) (node (lf 131956429430928) (lf 1130511270421233712) (lf 131956429430928) (lf 131956429430928)) (lf 13872496543863466164312)) (node (node (lf 1302667) (lf 126453166194790) (lf 1302667) (lf 1302667)) (node (lf 97318323159184) (lf 15435874394) (lf 97318323159184) (lf 97318323159184)) (node (lf 1558297154224209946) (lf 7453151215494289850380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173)) (node (node (lf 12282159251) (lf 7896026211044618059816) (lf 12282159251) (lf 12282159251)) (node (lf 499757) (lf 9150666050922397696102) (lf 499757) (lf 499757)) (node (lf 108203214782563847118798886) (lf 8191120065332397817882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533)) (node (node (lf 14966841503) (lf 1035922479409578028) (lf 14966841503) (lf 14966841503)) (node (lf 117661100425350) (lf 1130514567211335702) (lf 117661100425350) (lf 117661100425350)) (node (lf 1657386792662138960) (lf 8781695128555888640080) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 819749693805658123))) (node (node (node (lf 1237127) (lf 1138794) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 737338) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972254741) (lf 1130512371275055172) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652350)) (node (node (lf 14026940557) (lf 98966515908636) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 16643981418) (lf 1482805) (lf 1482805)) (node (lf 6376054863) (lf 7674539165976971395084) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 14496727176) (lf 918826689000734760) (lf 14496727176) (lf 14496727176)) (node (lf 1564830) (lf 137997836353544) (lf 1564830) (lf 1564830)) (node (lf 66527500755045) (lf 7305766427282834440228) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 1351717) (lf 12080414772) (lf 1351717) (lf 1351717)) (node (lf 13691871370) (lf 1130525562596212762) (lf 13691871370) (lf 13691871370)) (lf 974931) (lf 12080701492))) (node (node (node (lf 1269899) (lf 116554273030155) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 131948912263226) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 1130534363252768862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707)) (node (node (lf 14161207443) (lf 1080949679992553500) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 1117009263874310228) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401054597152) (lf 7453340366678639755276) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260743)) (node (node (lf 86871821664394) (lf 1116985074618499112) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033746499) (lf 1130485979237498892) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093864) (lf 8560081977201117233194) (lf 136355080093864) (lf 136355080093864)) (lf 3441021)) (node (node (lf 810742502202318980) (lf 8265105214304626065460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707854109071898132676) (lf 1130496975964553252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056371) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 100064886997046) (lf 548869) (lf 548869)) (node (lf 10847144907794660253730) (lf 8486511179185817124916) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8707854109071898083468) (lf 1130517866685792292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991349)) (node (node (lf 42334217805837) (lf 1008923970718318603) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1117019159478976570) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 7305541231908302716936) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 1117010363385856086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709958095056) (lf 5682272796012252938260) (lf 123709958095056) (lf 123709958095056)) (lf 3490125)) (node (node (lf 18143888187405) (lf 8264952087519248678956) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1130496974353940492) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 8781505956480817807402) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707))) (node (node (node (lf 1204363) (lf 9328869434) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 12214550582) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716465226540220432) (lf 1130507971483648042) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7986798647)) (node (node (lf 253969) (lf 123152013983755) (lf 253969) (lf 253969)) (node (lf 3288719401) (lf 131955623329876) (lf 3288719401) (lf 3288719401)) (node (lf 15101272279) (lf 8781695088973470040072) (lf 15101272279) (lf 15101272279)) (lf 3293463)) (node (node (lf 99516339626117) (lf 9150666010240467468316) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 1035951066443448416) (lf 34638576115739) (lf 34638576115739)) (node (lf 13134604255219358924836) (lf 7674728322658879438870) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3490139)) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366530) (lf 1130507970007253012) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449927759) (lf 8560262132181328658494) (lf 7449927759) (lf 7449927759)) (lf 819747494782369803))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 100062672404534) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1130531061630828592) (lf 6107619411) (lf 6107619411)) (lf 136905574121688)) (node (node (lf 2214731789) (lf 6346436651858344083484) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 118209782210711) (lf 92366090747944) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 137999716098084) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 8781505947684724785178) (lf 135805324288199) (lf 135805324288199)) (lf 3359083)) (node (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 137999044313114) (lf 50032947060803) (lf 50032947060803)) (lf 132507192074417) (lf 94567328858156))) (node (node (node (lf 1188972292932182020) (lf 16643981323) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 26941055131661) (lf 16643981370) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 1130525565549002822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139)) (node (node (lf 1204243) (lf 9150395794262824747036) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 963886874530332756) (lf 3557072917) (lf 3557072917)) (node (lf 15034212510) (lf 909804095509102604) (lf 15034212510) (lf 15034212510)) (lf 3473723)) (node (node (lf 50029725442067) (lf 963862685274521640) (lf 50029725442067) (lf 50029725442067)) (node (lf 516145) (lf 1130507969201946632) (lf 516145) (lf 516145)) (node (lf 66528037642341) (lf 891806189405683750) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)) (node (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 138000118136864) (lf 44535388921869) (lf 44535388921869)) (lf 13651122103079349665842) (lf 963869285632622644)))) (node (node (node (node (lf 286739) (lf 100064887128118) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 9150666023434607001652) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 138000118136870) (lf 7449747535) (lf 7449747535)) (lf 2040053)) (node (node (lf 95118293082253) (lf 123151745499147) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 13690945612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061472918) (lf 765686706262556680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (node (lf 450613) (lf 1035945568885309526) (lf 450613) (lf 450613)) (node (lf 6913040483) (lf 7231817312605183361044) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 121506572230797) (lf 819749697295401004) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 1130512367516958732) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 8781695107665167712298) (lf 16175177933) (lf 16175177933)) (lf 3506559))) (node (node (node (lf 1597587) (lf 126453166161978) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 12214681654) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353741) (lf 1130517867088445482) (lf 132506252353741) (lf 132506252353741)) (lf 16577781975)) (node (node (lf 647179) (lf 1080987063388209163) (lf 647179) (lf 647179)) (node (lf 7583703085) (lf 14362116182) (lf 7583703085) (lf 7583703085)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 8264916056523206393896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455804051482) (lf 1117015860944126048) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 61029942616103) (lf 855768595756744730) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 6375858207) (lf 9150548925446248644652) (lf 6375858207) (lf 6375858207)) (node (lf 116561924366468) (lf 137998775877654) (lf 116561924366468) (lf 116561924366468)) (node (lf 1966319) (lf 8560226106682844512324) (lf 1966319) (lf 1966319)) (lf 11275395112))) (node (node (node (lf 11074117765) (lf 819211) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 8855473083357955145782) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430150867) (lf 909831586185822270) (lf 14430150867) (lf 14430150867)) (lf 1941725)) (node (node (lf 3288473609) (lf 756690506016423964) (lf 3288473609) (lf 3288473609)) (node (lf 3959840803) (lf 868452) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 693631310576697356) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 14563860617) (lf 11275026472) (lf 14563860617) (lf 14563860617)) (node (lf 4228309039) (lf 138001997799494) (lf 4228309039) (lf 4228309039)) (node (lf 1108016365787996386) (lf 8781559990880253329434) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3506539)) (node (node (lf 6644129827) (lf 1080962874132086836) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 1130500273828397082) (lf 58829979607107) (lf 58829979607107)) (lf 1085498367919587504) (lf 94565113888779))) (node (node (node (lf 756683911430455428) (lf 1008918473160097803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508940) (lf 116554944118842) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9003002018649834291348) (lf 1130525565817438282) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293443)) (node (node (lf 5570224147) (lf 819740900128636956) (lf 5570224147) (lf 5570224147)) (node (lf 1098977826827436180) (lf 1008922871206723668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690018385) (lf 7305676342096147333132) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 85231410240267290920763402) (lf 1008898681950912552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 499745) (lf 1130522262853320712) (lf 499745) (lf 499745)) (node (lf 136905372803303) (lf 999903577189629990) (lf 136905372803303) (lf 136905372803303)) (lf 3473785)) (node (node (lf 99517413531813) (lf 8855355988668131672116) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495237412451287052) (lf 138001997414432) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007219) (lf 1035926879670681652)))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 100062269489206) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 138001997414438) (lf 6375989319) (lf 6375989319)) (lf 991351)) (node (node (lf 112711552835717) (lf 126452897726554) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 13691076684) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1071931485487153160) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 99516339626131) (lf 9150548916650155622428) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623145) (lf 1117010363385987158) (lf 8120623145) (lf 8120623145)) (node (lf 6913024035) (lf 7453250299084138692628) (lf 6913024035) (lf 6913024035)) (lf 3359063)) (node (node (lf 990878240020267148) (lf 94564711350316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1130534357749841932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999)) (lf 10469212171))) (node (node (node (lf 872488965) (lf 131948912001035) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 8486421108292781178934) (lf 128104984289445) (lf 128104984289445)) (node (lf 131956429430988) (lf 1071950177655177258) (lf 131956429430988) (lf 131956429430988)) (lf 8121147497)) (node (node (lf 1187979) (lf 9329000548) (lf 1187979) (lf 1187979)) (node (lf 132503030833321) (lf 136353804124246) (lf 132503030833321) (lf 132503030833321)) (node (lf 50033349713947) (lf 7010429357724455305228) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 1252047979033059346) (lf 819747495050919976) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4094124077) (lf 136347495776356) (lf 4094124077) (lf 4094124077)) (node (lf 65428391780391) (lf 7010528444612839030810) (lf 65428391780391) (lf 65428391780391)) (lf 3391845)) (node (node (lf 14966579355) (lf 1008900881645305900) (lf 14966579355) (lf 14966579355)) (node (lf 1468229559387799623) (lf 1130500273559961622) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 62129856913489) (lf 8781650089261079969866) (lf 62129856913489) (lf 62129856913489)) (lf 1116985074618007563))) (node (node (node (lf 13221798021) (lf 15436177510) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 13690830906) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1130525565012131902) (lf 14430134419) (lf 14430134419)) (lf 7986733119)) (node (node (lf 5436219409) (lf 8486276978811053899804) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 6510338079) (lf 7231817308207136849932) (lf 6510338079) (lf 6510338079)) (lf 3522861)) (node (node (lf 14496743572) (lf 11275157544) (lf 14496743572) (lf 14496743572)) (node (lf 4228341791) (lf 1130480481410842632) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720846534) (lf 7453250307880231714852) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408241)) (node (node (lf 12013887651) (lf 117659824472116) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1130512368456482842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958563) (lf 819754097556504628))) (node (node (node (lf 352267) (lf 1035940073810214988) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 123151745499194) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130531063778312272) (lf 52232641372183) (lf 52232641372183)) (lf 3449251)) (node (node (lf 10403094675) (lf 918820090991296540) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 1035944469373681748) (lf 4228309031) (lf 4228309031)) (node (lf 1585320401457315920) (lf 8781415867995595816972) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)) (node (node (lf 711654513434574986) (lf 1008898682622050344) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 666609718516678668) (lf 4765294659) (lf 4765294659)) (node (lf 136355549880550) (lf 1044946171204288550) (lf 136355549880550) (lf 136355549880550)) (lf 3375485)) (node (node (lf 774711505958748292) (lf 954862083760619572) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713566560397) (lf 138004279394336) (lf 112713566560397) (lf 112713566560397)) (lf 2023603) (lf 1116991672963498036)))) (node (node (node (node (lf 1138823) (lf 112159514787898) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 1116992771199549494) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192783) (lf 138004279394342) (lf 62128917192783) (lf 62128917192783)) (lf 974951)) (node (node (lf 7527046280383705464964) (lf 131948912263179) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 123159530176596) (lf 4228243495) (lf 4228243495)) (node (lf 123709622509781) (lf 8781505937789120135176) (lf 123709622509781) (lf 123709622509781)) (lf 3277077)) (node (node (lf 14295474325) (lf 1035913683048103964) (lf 14295474325) (lf 14295474325)) (node (lf 991273) (lf 136347495727194) (lf 991273) (lf 991273)) (node (lf 57731139018789) (lf 693636808134836246) (lf 57731139018789) (lf 57731139018789)) (lf 3342681)) (node (node (lf 2214846487) (lf 117659287601196) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 137998641709076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856897071) (lf 8560181067388035842110) (lf 62129856897071) (lf 62129856897071)) (lf 85771235917852))) (node (node (node (lf 2483134469) (lf 14227767307) (lf 2483134469) (lf 2483134469)) (node (lf 127555161366692) (lf 954863183674900534) (lf 127555161366692) (lf 127555161366692)) (node (lf 1728595) (lf 1130512369932877872) (lf 1728595) (lf 1728595)) (lf 136905775456473)) (node (node (lf 1302663) (lf 1080990363735162982) (lf 1302663) (lf 1302663)) (node (lf 131953275011240) (lf 868442) (lf 131953275011240) (lf 131953275011240)) (node (lf 1558295504352788506) (lf 7674512144379207122956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 12282224791) (lf 8264961092519480180776) (lf 12282224791) (lf 12282224791)) (node (lf 499741) (lf 1117024657037197418) (lf 499741) (lf 499741)) (node (lf 131407277777123) (lf 8781415875692177211418) (lf 131407277777123) (lf 131407277777123)) (lf 3359079)) (node (node (lf 999903581552459926) (lf 9150620983040286703660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457193447558) (lf 1130517865746268182) (lf 126457193447558) (lf 126457193447558)) (node (lf 1657386792662138928) (lf 8781695132953935151192) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 94561892663307))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (node (lf 11476942986) (lf 15033172026) (lf 11476942986) (lf 11476942986)) (node (lf 12544308436063486623812) (lf 1130517868833275972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 210014640521278)) (node (node (lf 11879456905) (lf 7822230220953321111580) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 136355548954736) (lf 3557187621) (lf 3557187621)) (node (lf 6376054815) (lf 8781343810401557757964) (lf 6376054815) (lf 6376054815)) (lf 3522869)) (node (node (lf 1269787) (lf 7896161319033439420456) (lf 1269787) (lf 1269787)) (node (lf 12819284126) (lf 1130493675550572552) (lf 12819284126) (lf 12819284126)) (node (lf 57731273498665) (lf 7453340379872779288612) (lf 57731273498665) (lf 57731273498665)) (lf 3359091)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (node (lf 112163810721930) (lf 1130531060154433562) (lf 112163810721930) (lf 112163810721930)) (lf 974899) (lf 12080021515))) (node (node (node (lf 1400971) (lf 1008922871206674443) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 1117015860944044090) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110881991) (lf 1071984262515638376) (lf 122610110881991) (lf 122610110881991)) (lf 3178761)) (node (node (lf 12013756563) (lf 1116978477548388380) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1117009263874359380) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179345) (lf 7453376395475658784780) (lf 123710025179345) (lf 123710025179345)) (lf 3293511)) (node (node (lf 1286173) (lf 8855473075661373751336) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1130488178260787212) (lf 5570617411) (lf 5570617411)) (node (lf 136355549880488) (lf 7305766430581369323562) (lf 136355549880488) (lf 136355549880488)) (lf 3473789)) (node (node (lf 30239321546787) (lf 8486466143189543338036) (lf 30239321546787) (lf 30239321546787)) (node (lf 8117504253868195217548) (lf 1130500274499485732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795) (lf 12214951990))))))
set_option maxRecDepth 524288 in
private def p28047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc732835d033606e40de8bad17ba2f1c06681330d421a943b987510cfe1a6405a8417082610347628bd89e8b1d443628e57179539960da8e551cc93d0e1668355065d3d0637586f10e5212ea79fc32f0cfb19f43714f3d8b8a16ba3c2c7870f0a38ca79dcbcd0b062f6279cc219179537a66f48b5a9e6f17f42f88ed79dae0c2279ac5f90be216cc2d785710aa53cce1488293181d3c5e20b84131e2d3cc61138bfa9e5f036448f4f2d81ee39f2795cf2b1e5a2dec0c08b7e9e5b061c0c18b9a9e572e745e3818517013ca609980ed01d22e6a2d3c6990d8a02d42d3820c9e4f094c05a8e890d993b167628f089d3730b47048c2a8cd70a5c05a86970cd61b0c74d4f2587ba3c241f1803701153c8e0e5853904193c8672b820b0a7230aa78fc7650d853c763b286829d2f086c74b4f1b8b06306278cc41508323c5e60c8e09182d3c5605a8eb302753c4e238847709d63072788c0d701693c3e3c386e298d314bc29c8c689e1b0e1c2034f0b85f62932784c0811c120f745c783f518c93c1e06980cf16b93c16529859d14993c0e60c853918c5394e72982b49e032f2c5ec85391c122f5a6edc5e70c92376c3af4eff9df6197a77ec6071c663bee3248ddb0f093be658587349def31947638c749cdb148c2f38e6d0e693bd670085228efb1df43244ef381ba3bc6027809a9ddf1dd43664eb19d621b0a776c19d030602d40458eeb8d261dcc345491f80f6011404d48d791ae23840f3891e9dd3166c5414e838c9a3a0a755c64d008a011c0cb469d882a106463146738e0219c605a86730d39199635f86c70cca19c433f86ff1d553b9e0338005040d3b963358ee38d2e02d2755ceab00cd3b863b286fa9dbf09ec12d4c31986a18ec6184edd8d8e1cac37f4edb838a097a76cc1cb040d3b5e0dc835c9dab0df41da4e6780f6399a769cecf04093b4675686c49d9f1b140768eac9d9b0df423b83b89d9714e41da4ec99c7e00b412f4ec7890e13aa762c03700c53b0e20a84191d8331047048c3e9d7f38246334ebd97ae38245ec4ebb80c6000c0994df1809237c275cc08101813ade75980b49d5f3abc05a4eb58eca1a8a759c6a31d631d9434b4eaf8d323ab670281329d57001c1da4ea980ea01dc5e64ea78ee61a82752c0631d4702d4728ce510cfd3a8606680629d3f06f42734e9d86ba06e471ece3d06b53a6e72b82f306b53a660d281329d2f00e40314e958ee61afa749c0bd06b93a3e03f8e8e9d230a3c747c1d104bd37be1f18e0907ee0fd46358c6118f2102c1bb8e8b18fa139c27584ed08e237ba746c7730ded3a2e20581a9016a1a4c34b86650cd61c2437d842509a20eca744c7750d293a1e17983609d0b199435a81c29cbf397c34d4e499c920302741c14b03253a06022806e82f301f40bc4e4f9c9e060c03d8b969c9317f42f8805d0612392273fc6650cfe018a73ec1b51c7d39ee1028e798d4a39de3a886c49ceb04cc0318e738d421dcc33f4e7181be0302737c0c3018139b63c3875e9cd701fc12d4e6980f60302733c3f507b939962fe85f106120d82731c08107c13986173804103d1397e1028e5d8ce21b1a72dc17d005e0f8272cc7890e931dec3a441fd8d8e02d4338869a83eb07d400d81fc9cab01f472a4e578396081272ac0f902f9394e05a86d91ca31dcc3494e4f82fe06040c18bab172e013404d4e4d882e104c725cc6b1c1231ca724c0bf06c1391e05d83608eb716fc33cc6790eb5391605d835c9c87185c32e8dcb9b9618f2720c0d900dd38fe03e817c9c7b17f42f88308894318442508642889b13342264e3b895e385a33dc67b0ee138e630886509c6f01b40ad4e3582860c22719c6170cbd38c631e86070cea1da2717c11d1c57184c715467d8cfa38b63bb86489c570b4c1764e29837a0d72713c62d1c2d1de627c872d0ceb19d43bc86489c43388427c4e258952190a711c6230cbd3886388877b0e59387e08f81929c3b184422784a30996047c2344e1b8886118270cc62b0952385e30786428ec71d8c2f347138eda1c4a70ac60f0ade18a432047218e4e1ccc37447178f0e1c8236ec7870e2d19de3b686dc889b02440ca437b8c921ddc3be867d0cee1c8439f87390972148429185dd06f6010c29e81c708861134709c39f002a1bcc3b986629c23196c2de87850f0e1d52707c4f71c1b1dac3b6872e84b301fc0e882588207121c24281029c170e341ed4e0981020e341f04e078c260baa702c7510d49151e1df85410a8e1812701c6090a4e380632487390eda1df20e9c1d303aa18126ffc05f077d37f602f83bc9bf718ac2714df98c521912214c409085137de26284069beb164c32846478c1e191a6f9c05b01be08d40374df180b608e40374def876610946f6c6f7091f1dcc38443db81020f6a244c48f0bea12226f5c0bb09cd37a65b584b516e1378604083871bc1379e02f8385077d379602d80e100dd378e02d83be9bc30fc41ed4ddf899a19426eec4b90c921c846edc7870eed37663b487378ef61cda6ebc26d1bab192436a875d0efd374e2c98dd1898a19426e7c6030bea0c226e6c3cb097d372e3b38b0b8f0e1e12575caeb15e6125c5854aeb8932126c5754dc988a2114c0194dc7855e17026e2c2cd06920ccc1964d9d9b52367429c8d6e9b87289424c8a28927f0c5418f893f093224f231ec6070c79) (q (ReplayFast.packedGroup 6 0xc347c64f0d83fe06d40db819b017a3d245f58c57019a018c33f86830ee61d9435086b7026604e407384d51f0d0a060af8f2d036a083c10a82231f0202ec10782c5042a088c14081ff1caa06d42fe85f1061a057c79681b703363e147ba87511f1a3e3c78686591ea630227c7c1b717ee3e2463e85c718f52fde5fb85c717f13e361a68a149e1b083c10a822302be3cb40db80bb058a3e1405e864d0c96160c32c8c6f18f60f741f085cb1e193e2e5f88e0917dd3e2635c86a5033602f4099813901ce13447c3c17b02fe070a7c2cf871ec230cc7c28c349f0f302460586590b8e30327c2c5c70cb230e27c1cbe71ec22f8a140c0bb019a03140688be317ee2e045f982811ef3172c16041ff82be3cb40da81ff05fe3de4107821b042a088c61d8f81980231647b08c27017602f4326864b058a3d4c2e385cb18b6160c6288a3f87ba3c341f041ff836a39545d78bb903fe0dac7bb43c99caa2ebc0da836b177107fe72a8a3f16fa00dc0db8bc11ef606d45dc829f175e03340cd8f7f016a1a543ba86670d261dcc33f868b02be3cb405d80bd00c6083c0ff83c902f605fc044826105790f2672a8baf017a00bc07380f707c200545cc8bbd0792061c0454a3f9caa06dc5e08f7b036a2ee414f8baf019a066c7bf80b50d261dcc33f8f47173200e4031820f042a2ec451f8ef09eff01dc0398bb51efb09dc5be4f7b8826105c5de8e0917753de60da80bd05fe3d245f580cd00c619fc34087730eea1a4c350868d1ef202b414982991876309c7a5827704be09845c6802d011205fc0bd4f79836a2fac06681b718ae066c7bc8ba701d204d423b8c4d1c12314403c841301693de60da8beb019a06dc62b819b017a3d1c07b8b8d02f601cc0bf80b50826103420b8f2518a13dde61d82ff176d28fe72a8a3f17613dd614c81cb00ee1a6436280b5041a14a42d185b31c9a31f27b9c0ed034a01dc19482ff02de3d7c75a86ac9d13005405a8e890ccd3dc62e385ac9d1f2ffc7478c229edf3dbc5f04f6183a23d827b7c32918711c06376870084ef01ec13b825a9edb3c646108f6b8b8e16ba775ceeb01693da63ba8f678d2a02d2247c0b50856123c3494f65819a2f92794cf29026601f4073817a9ec7308c1948c3a9ec301fc13a825c9eb317e42f88f589ebf03b40994f51888e134425d4f2d92e61b8c0308e550bfa17c40a98f2d060d3ce63c486e58ef61b92371cf51179e3ce43714f519ea22e6c371820f1ebe016c02380df00dd3d7e3718b5b043e2f2a7aec6a50ea21bf41db4f5b8eca3d5e37d83b49eab2f247a9c0db05020af27a8c6e306323d42778c07b01b60a047784f51820a17f42f582ed13c119c6338870c9e9f17ac2fe82ec9e6f1cac3374e518cb22f12712c0b51ca2019200cc019008a06640bd4973931e25ca52ac5c90b5d29062cb85568cf719ec38a4a3f8c9a02ec15e82810331260625d89778f121c8e3bd872292e71b8c1ad85eb0be20c7c1898a55148e190c25484b11482138c26c8c568ed71db43b5496d8d3602d24a3cbd31caa2ee2371c249128e0d34371471d8e3a1ccc3c747118ef61c42371c6e306ba09244b9864d036a06f45ee84d309b225dc4b684a70a09250619a82cb065d1b8e5e98e550492251c2fe85f106661b8c7a1830712811b8e4b985eb0bfa17c437586f10f220c1c4a08e23062a13644c08e2512d909261248e9d0dc628fc732cbeb06e230ea70dc3e118a1294e32580c10b5e16cc06e85710ba9292e12f8c26947f39542fe85f113930c1c4c7c34d1ead1b8e1248bcf1d3a0d9c5e9424984921b8c1ad82491e6e1b8e7a886e3069a2f4a387c5fd0be20c12371ce550bfa17c41838f510dc60adc4c7834d1e9d1b8e7a8834d0bfa17c41838f510bd62ee473286e3046e190462c8a4b14aa159c52946e3948e2d3419985eb0bfa17c41758c0113920b9c16f831b065e29543718643095e1e1c2498a3f0e1e386a7a8c5fd0be23d4c7a88f549eb316bc2a74f5386ba06d40dc8f58849317f42f88f53049239541848ec484933d4c1308e6b049220cc5e68bcb1eb20a640e581b904ae0d8436782f30eca1b0c72b4f59975a17f42f88bcb06120bec50d4f5384923d4c7aa4f5786a2286a7aacbd30bfa17c41a8830514353d4e2fe85f11ea339541838a1b06a23d3e5dc8e6585f6304a168c64b085e1742124c24905a21dde0da835c85a30b4437187870eee0cdc7324f458c42135432f4e65968a1922124ce65069a2f4c72a8bb904c23d2c61382491826395c363872b0d4e17f42f8830d148e3d1471f819b036e315c26c81389e8b0d347328bd31caa2ee41308f4b184e09246098e570d8e1cac35382d10dd61bc43c880e7026604dc0d686210cbd39961a68e651e8a0bcc7628e5505f62ee27a6cc51082a316a7a5c07d04b53d161798c131d8b06d41b04e6585e60d345e9836103722eb417d8bca923f071412e42d1869a0b42471c03d00cd0b4619b832f06620b4416682cb04923b147a58e6516b60984722864d0bd617f47a2819305da247c79588e29e8b3d340cd81b9175a04cc7a286a49e9b17f42f8836102960c227a5cbd31caa2ee45f5819f02661a943a886c51e953b167628bd317d603347a64e55836639527a6cf4900c619fc3b986bf1e97395c6094f4780fa3d1a7a4c07d006e00e45c68ba71e8f03dc0c6817a9d8b) (ReplayFast.packedGroup 6 0xd3c0df81ff147e2f1a525c0cf1ce924de1a68936947f01d417f829f033602ec7af86a50ea21b143688f49041e086c10a8be91f060af40e5832904c209421a7c1bf17c90d2e1a88f8c854f19646094253842a00ec03142298b6615bc2d741bf819a04c40ff819b017602f411482f306b6094c17f8bd300ea0a9c35c81bf18a60d2c01a8037007600f45c68c011896027477883f71eee314410d829308123a8c034434b83fe2f4c0768075019a066c05f80bd00ca19fc3b986630d42005409a837508e20f84628837d077a31320dfc1ff17a603b403a8131037e03340cd80bd0696019433f87730cc61a8400a813506ea11c41f084e318a213b41a7434b817602f401a8037007a2e341a58c4a869f07fc5e98075019a066c032867f0d061dcc3b286630d6e00540e18379069e312a35cc0bd038a072c525434f817602f40c08183174e2e34026834b87f20272153c0cd033605fc1a581c30d6e1d9434182a6869707fc179835b05fe2f4c0768131037e066c27684e308e204d435087730cfe0a9e32681ff032a05fc179835b05fe2f4c09881bf099e033403280690076083c10d8e251eed094e11482f306b60be46094229819a04c40ff819b0696094c5e580751ebe1a8435287730ea21a2c33f8699069e02d41538bfb007608a403142a7819a02ec05e82a700c600d401b8b851de2026c608827b1e650a9e0ff8bcb00ea033405d820f054e304477882bd170a0984348c0370d710d3e2fe85f90be23c6478b8c21183a16cc0de830d18263e341b5898f079a304460c8f6d1c12154a129c0cd03fe066c05d80bd0c9a192c34885a704a62f3c796834f17923d845e682991cea083c11182c517be172c2e38be1147e3cea1a7c0cd03fe066c10a81c71cea3aec150872b17c21b1c7a942538336169c34880cd00ea3d7c35086a50ee61d4433f86990d8a094c5c4834f006e085403145a7819a086c1498e7484a7066c7af86a50ea21b1435087730cfe1a2c34880cd04a6169c73a80630542001401d85a31ea70824728c5290b65169e06680bb041e085411182bd058a098472885a70542168c2e38c351ec2302a728c075017a0714002825f170e1ae60c180888b4f01d40cd86c5041a14a42d985a70b4730e47b08c0c84a7066c7af86a50ea21b44362869900ea033405d81cb053202d473a820d041e14a415e85b304c2094c1288f750b460ca40de8c5a8d2303340cd80bb0d2201d47af86a10d4a1dcc3a8867f0d321b1436886b9041e086c10a8223069e09dc15e82c51ea609845fe8c0b03960a642e38253016a08342d18c0c869f066c74781cb053202d41068ec30a5216cc624434b83fe19340ca834b0d2201d432681ff032a066c3488f5f0d421dcc33f86a50ea21b1435c82150436083c35187650d5a03b40bf834f02e205bc25a8e251d1e311412381bd1ec5389613b8f5318122ff40de8f7318011ae6066819b1cea018c14982990542001401d8e8f041209dc29485b318711a4606681ff03361a4473a829305322f3c13b8bcc8d2307fc107821b042a1a421a7c17f019a07fc0cd834f0ea21a9435c8f5f0272070c5ec847109da38242718bd708ee2f721a7c0cd0d0a0d3c03246919eaa2f3a1a7c6990c9a07fc0ca80cd033602f401e834f1c120f7473383f70132317462f825b081630a414c80b4869f00ec6028691041e086c1a74691819a066c73a829f1d3a31421a7cf5318810d2e32681ff032a05fc0668131033602f45e5807501da3d7c35086a50d461dcc3a887650cfe1a64356816f02e20d2c60c83dd07ee3c3460a434b80ea066c2fe85f1096a30740de830d1826263c1a583cd016907fe05e85fd0be239540da81b703fe39441a7830d1eca304c60e8be5173e38946078f4b04be0984016803102f60f840bf8c1900f20dac7c68c111f1209dc3a88b850d2202227c8c64d0be217ec03b807300f22f9c5c38c2d1d36382473384770922141c61784f3110d3e3e14d829118753e165c08f4717390d3e72881b7036a0d3c17c8c568d1b160c637434f83fe06d40cd80bd1eca304c5f28f17173e38946078f4b04be0984016803102f60f840bf8c1900f20d3c3ba868d01122e1413b8f7f86d630421a7c695069e02d2712c1ff173e3c5c0da8c131eca066c03b829b1c492e7e01b8039170a3d1c5cf4f0d807a019276dc2a31871394672a81ff17650a06279842a83ff06dc0da8e55033607fc1408baf17722f04066829f1ef63c347bf80b50d2e1d943618edb042a2ec47b08bb50396083429485b31ca13b6e05e8e57040a3b6c5da4f0d9caa06d41408bb91e0f2ebc1b58bb6850301841408f0d019a3c1c5f44f0d850207fc72a81b50bfa17c4186815f1e5a06dc0cd8f0d0436085461d8c4517d23a3c7ba87511f123e32786c1ff03363c3414f8e749e9302f472b82051db62f9a73acebb0e561b1c102800f000a39d2140c1ff036e066c05e82811e1a0a7c7c28f491d761cac3638e57040a3e1e76d8c329d771a1c3538eba9f0b0a04786829f03fe066c06680c517023d1c13b8b9d17ce03a47688e569e930a04786829f03fe066c7a487510d321b14102820b001614a405a85b31f03106c7264f4985023c340ff8f491f123e02758ceb104153e060ff8e55036a17f42f8830d036e193432c84d317f216bc2e4850714513d261408f0d03fe39540da85fd0be2))) (q (q (ReplayFast.packedGroup 6 0x6fe11582a70b6614a476781ff037e19c45ee8bf500ea0334726896f1c9e0dac6224e4f8b5e16cc2fc85f11ed617242a98c751c1210246374e4d8ce20a9c767821b044631147b58c7a92df066c05a86970eca1b0c05e81fd1db23e1a338c22b054e16cc29481ff033602f44b78671178e03344668c4704be00c40e283e103fa01e45ec4c479d522f3460ac1cb03f9233620984171d7919c64b7822b054e16cc29485af033601d4338834f119a07f420984171f15233606780d117d217245f9434f817a07140e5834e8ce301d44b781bf04560a9c2d985290b5e066c05e85f90be2033433885590aa60ec470488cd038a00140e5825f1d36104c7524c0b9cfe1a4a466c1fd081a104c63685c906d63102338c0cd00ea25bc0df822b054e16cc29485af033619c40e381fd081a302c7b585c918ed19c606681bf054e3b3c4668c0b06d619c2605c5b3082e0dac5a6cc470a8a30fa4b7c1bf054e16bc2cb8ecf03fe086c10a8223169a2fdc4668c47019a1714338840d188519c60ff82a717ee01d42cb85af169a08ac0cd867112dd2fde5e78f6b17bd2d365fb8be892df0a9c2d785b51d9e233462385c50502310a466c5af0b6619342fc85f11ed617242a98c0b0a0e31dc7048f6109e631c461a84b50d230ca453b41bf84560a9c2d98529070606e476781bf0336251c5f586b918ae01d4066838103fa086c1118c3b1ed631621c0c413082e31447048c4c84570a9c2d7838303723b3c0df81ff017a1934115829f05260a644a38beb18ae309c61d825b1ed609dc2e482b718b206545c6850718a6088c1c0422b854e16bc1c181b91d9e07fc05e864d17962f946098c1d05360a546078c1104b63dac13b8f610b920adc60f8195170a2fec2838c1b04560e060c184f311990a9e1c181b9054e0cae19582a10546304a195cc21053e316a153c96f070606e476781ff033602f41538c2117c22fe462d8c7d1c9a01d405a86930ee619fc1958c3904be07441298c0c865707fc5f080750336393405a86950eea1b3435580bb017a0ca40e5825104c2393c0b781730022000c25a8c731c120f7463583e31dda2e5c7338e8b18f10a9e4b7838303723b3c0ff82a7183a315c5ee832b18660ca41c084150832194e75f8c6e87030cac61981cb03fe2f7403a819b017a02d434a86970eea1d9436686fb04ae160c6378e0907c2319c1ba8eca865707fc5ee8075033602fc05e825f006207140e883e1181231bc10a841503fa14a429c83bf18cd0a9e4b7838303720e041958653054e2d34348821b042a3a3a5a6c1b90cb21ae2348c41b033601d405a86930ee61b640dc81fd0cb202f46138c3b04b609842ce82b48ca70e0c0dc81ff0cb22f4a195c38303720e040ff832b17a62f1c1b58bce8703106c4b781ff033602f41c08f2d1796194c7548bcd1e7602d42c18e0907c21a5c7808ed317ad194e0ff819b017e02f412f82771ec200c40e28b7f179201cc10a81fd0a5214e41df8bd68703106c4b7819b00ea02d434987730cfe0cac1c08be504a63e0a1c0c41b12de066c03a80b506561a4c3b9868b070606e432c8075017a309c12d827704c21a445c6432b883625bc0cd8075016a1a5c3b286fb0d2a1dd438186930ee61a2c1c181b9017a0cac70483dd07c20f8c1ba8381070e10747338653169a3b2c5c781831e492d3603a8c15170a00f40c1808a870302f41c181b90836066c03a80b50d2a1dd4381832b07c20dd470486970eca1bec1c0865397ca3b2c5f74381870602f40dc841b033601d405a86950eea1c0c19583dd07c61a4c3b987090cb2314c2798424865701d420d8659169a314425a858314f60f5c192832b0ca60e0273bc2fd1bb52d0e2c18a7a92df0e0c0dc8ecf03fe033406780c501a22f1c5f58bf517f22fa45c08bf304ee399c5f38bf10652160c25a8a7a87073b3c0df81ff033602f45d68bb3178201d473b8f7b07062ed412f803103a22ec410a896f178a0a845a181fd019e03147be8bb6968702fc2948539077e2eea4b7c1bf03fe2eb47678bc1017a0e0c5da825f00620f845de84b5176607445d8821504b63dec73b8075033619342d985af0a523d4c0fe8293176e172415b8baf177e141c279896e83fb07f41034383837e3b3c5e08f7b176639dc0ff8bad00ea066c14c8383178a16cc2d785291686081c363872b0d3602d47a9c0cf01a22edc2e48bbe9687086c1118bb71ed62f0a1c1c1bf17660a647678bc11ef607fc5d680751686066c7a98bbd096a160c53d8653064a0cac5d780cd016a1a543ba870307ae0e061c083831bb53d4e73b80bd1c120f845dd83750a720ed437f872b0d8e087c1034ed386ea3d6a767c1bf037606f45dc8ebb86d22eba751c409016939de05e81c50396097c5da4a3f882a10647c5495d8b06309a1a7c25f17cd06fe0df81ff147e24ec1a78bc6927706f45f5434f869e087c09881bf147e2fd41a785fd0be2257418682fb127538963bd87618ec2179a49dc6b903363b4c05e864d0c960a4c14c82a11876309c62d825f04b609dc2d78031171a172415b83e118a6100c62883e712752576076834f037e1934325835b05e638945f884b51cee0a4c14c82a117d22f9c5fc8e6b04ee16bc5c085c9056e2fcc20183e712b939de0cd8ecf1e9138960cd80bd1c120f845f7803108ee097c09d8be70d4a0a6473b8e56947f) (ReplayFast.packedGroup 6 0xf7a772cee51f5e3d527d2c59b0b3a3ba40b4892298b73a7462d4ee59f4a3d5470480911f0206a403a8c39181e309c1508f9b1dca1b0c15081bf06c20bcc10f8f209f673b4c7338c4298c330846248c610436238a7d2cf551f4a3e6e04081bf018603140688f9b04be008c0604fa581220d1c1958f551f0206a403a80b50d261dcc34586591f493eb601b808c9f4b020403a81bf1872096c12f8261006207441ef8c0d07c637bc01d808d172d3d5604884b518e63eb4616829d1f0206a403a8f55016a03345f84f55812212d46398fad185a0a740df86970eca1b0c7aa8fa518a13eb604884b518e63e040d480751f5a033c0628c4104ee2e42335c21b0cd53ec629b85331bb53eb603f825f1832008c01881c503a20a84602821503fa14a41df8f029f4b0d841798c19043e395a049c2f7183102460df80930122020470483dd07c2319c1f18375046231d4464c08107c200947dd4231881603442d785b30b6a14a42138ded07690246464809318de024403a81bf0b5e17242e28c4503fe31ec6198fa9052208c406785b30a5230740e58ed903fa1b0c1e687650d9e095a464c09318de31d420488c918663ea42d98529012631bc20480d100ea3e9476a8c670a8a307463d829903963eae11181fc9dab102476a48c98b5e16d42d9809318ea03440488075037e192c03f825b04be3074130802303a2030460482b9042a31142ea828f0526394c2b8808f02c623227d4c19d17e93e96637840901a201d437d87650d2e02d414c8c1c9817097c60e81d1053e302c6044ed3819e03145c44e8b807a3a92603c709084d294e0e5890d843607f2049c4b5037e024c48685af049a3eb2486c0910c9a141c2698a5e886713cc4144093896a06fc04985af049a0a9e2d785c91f4907fe03f825f00463a2a049c347037e19343258433048e0a6c0ff80811c120f741f085af07c600c4012801d06ea0e1c2da80c1080e030c04980db14a607dc6038c0317de0a9c61f41ff88660a6c0ff84b5035201d47c68c6d01a2103405a86970eca1b0c2d9852918320bfc0e5820c886712d40d4807508662434040802507c107fe25a81bf00ba07fc2d785c91da63e96620836b17e13b4e0408fb907b93a2e325807f04b6097c06081d11f6107fe02e8347035201d40df864d0c962434123829b1da6020470483dd07c203042d783e3006200741ba8387018616d4203809301b6294c0fb8c0718ca305c5f78c3f081a086c0ff4c07835201d420b8e8b180e306c5f98c43042a07fa769c4b5035201d463680d1081a02d434986970ee61d9438486fb0d8616bc2d985b50a523b2c6318545183231c41118ed89d971034068842b09a20eda486c4b5035201d42198faf1f4a3a6a219cc6d081a3e8a048c16b012206fc7d983291f5630cc011801f04bd024604881bf0b5e3ea4126c08107ba0f84219816d804a0302048c64b1f5202041ee864d07c20e1c2038375004a0f8c7d78ed3096a24340b6816b037e16cc060852901223b2c7da824d1d3a314a7dace9d1ef93b2e74d8ecb17693ea676984b51f693b4e25a83291f52008c00f802504be3b4a486c16b037e01744868fab1f670d7462b4fab80ea06fc3258329186601fc12d8faf04be307463781c503a20a7c60482151f563ecc63a4fab81a210247d5490d80ba06fc7d4890d06ba3df2486c3b11f4e12d402e8fa91f6e192c03a816b096a105c7de808107ba19341f08387080e0dd41f1805d037e0304048824d1c8a314a126c1691d1609344864fbd837e314463680d106c20bcc60c82991cbf072c10f8e5f01693eee04083dd0b5e3ee621980c09f6f01740df8fb501023ebc6138e4501813ed60df8fad86ba31427d4c4b502d601d40df864b06523ea47bd807f04b6097c0e281d11f5e3eb47d9c5af018217247d8c0dd051d3ebe03f825f00620f827d6cc6d18323014068840d053e08547d5c5b30a5207f27d4c32902d63e927d1cc2d18da01fc0688fa29f4b0ec47d28fa78bf217c42d785b30b8a154a7d2c417096a01d40df864d0c963e9404083dd07c20f8c0188375070e101c0418fa71d16097c7cd4e8b80ea03447454fa7852a030412f80db18453e965f88c2d019a01fc7d1c25f1832074414f8c05181702d410a803b18153e8663e847717893e7e5ca8e6718e93e765cb8e6718f13e6e6198b87185e12d47338c2c9f3331ac5f78671081e060c7844f97800e0192346c6590d193e567b28c269f2719646374f8d978212d45de4f8b98fa12d47254f8998d619646334f87978a10545de4f838eca19a27bfce9b082a30e27becc4d18ae382425a8c509ef73a6c25a8c329eeb11dc09a4f6d817602f4326864b0136028400e805107c20ff27b2cf5318713d767968f3b9e762f827adc58307ad3d5632c8c729ea719646194edb85363b6a792c4711e2f03b409a4ed387c230b2247c4f3091d3b3e49d8bf49d97105c23b8f5d02693afe5f4819517123af60c188f49d1f0d146ed4e7f85360ca4008801302ea0f3c12b4e4d8cb231124b7ce0918dd1a762c18e1a8ce31a74635841118e50e0e62b81bb17710a9e01d822700c61a0c3b286db056a0dac1318c2684571a4c05a41ff9ca60dac6138263180106fe1c181b9037e2f946098f7f037e2f9406681ff179601d4115819b1d9e307478b80b50d261dcc38482a70b5e16d42e482811835)) (q (ReplayFast.packedGroup 6 0x11c478b83c684ab02440df84e709da13ac2388167053601d40d380b50d2e1d9435186950eea1b3434987730e120ca42678fb90396095c1e5824d078e09541e985ab0b6a10a45a0842f14ad2d0677b8bbe87a714a40fe821b04462d321e3cc6b1d8e2f12126c1a700ea093212ac0b50d261dcc3848347037e17f42f8825506fe31ac02f8ec717060c345e282ff0ff50dfe2d785b30b92171c2948fab18ed09560df84e709da10920e7c167053601d40d380b50d2e1d9437d86950eea1c0c36686ab0652024426781bf078e07245a884eb08e20ecc36686ab00ea0044009837f02de09441a28ddc83930ca414d81a700ea12dc73f858307a6095c41a825507c6003c0e481cf039a098432a816f02fe0d140438ddb16822d1c02780a29e330bdc72b43c782ce0a6c03a81a7016a1a4c3b98709012206fc1e38c730b5e0a9c27385b518da3b7e276842a9db716bc2d98c0d8b8e154a1e3c167053601d40d380b50d2e1d9437d86950eea1b3435580911cfe0b220b3c1a7012201d40b3808107c200c41e3825f119306fc1e28e9b0832102c61c88c9185d0f1e04083e10062097c0df84e709da02041f0837507ba0f8c1e28e9b05921bdc37d87730eca1c2434b8425016a30bc4648eda82cf069c04881bf181630340b384190ce210547bf805f1d8e01fc7c38f1905fe2fc42d38b8318810b260df8fb282cf30341518075034e02d434b87650d4602440df8fb502ce0f1c7dc82c918c63b1c76f8bbc859302440d382a300ea02d434b87650d463ee425b82c89f7306fc60b8ec717663c9679284ea85930a8c16480b49f633ddc09c8bb6859301fc0df864d04b6097c13081c503a20b2427584e703fe0d92164c6970eca1b0c34987730d760a8c5a78c3f1806086c01d81e9040e0814164833b1f610f1e1518075034e02d434b87650d861a4c3b9867f07620f1c60c8f031882086c77343c780ea02d41e3822718213ece27584710765089e03f86930ee619fc12f81d117f600ec1138062878f0df405a86970eca1bec0df8fb282cf01fc03a80b5012206fc7b0827704b6097c1308023038a059c5c183c718c52e0e32684eb09ce030423f80e30a150f1e34a87750cce1a4c3b9868b00ea300c5c7803b078d059e03a80b50d2a1dd433386930ee61a2c5c1803b1f7230645c2837d02cd3ee629c821503f92e0e34a87750cce1a4c3b9868b00ea30145c1837d006e059e0b380889f6b0a8c03a81a7016a1a5c3b286fb037e30b46078fb518563b1c76f8bb49f6b06fc1be8fb38a720ee423884ea981b02446058347037e17f42f88c73181a19c41e689c99d8e2722606cc3918420d1c19581a700ea02d434987730cfe3eb4624821b18193b7e27580ed05fe11c478a4c0d80fe019c01b803b172e3b7c6064fad8d261dcc33f8c2104a6168a605c1bf034e14cc7ab8c0b1f3e3b1c7aa8c0f18462ed47d4c21b1f470bfc73a4f9f9f36318c2048fa718c93e6e1d8841108163e9c6364f57852a0a7c6084c0b837e14cc0d38075016a1a5c3b286fb0d86302c7ab8ee59ca23b927abc4eb08e2069c03a8ec71eaa303c1268bb49eab192c2d785b30a8a07fc2ea4ee5982e30ac61f807f04be086c0e28206981706fc275847118160df41d94c0b87623e9c7d1453389d6139c1fbc64d0bf217c42d785b30b92171c2a9836588fe142a126c0ed05fe3c52048c091049a0d947048c6707ee3b946058c5718fa307414e84190a65302e7728075034e302a772c0c501a23e7a605cc7d053a38246338419016a1a4c34b87730eca19fc37d8c0a9cef192c20e85b90ba22a262d08a88981731f46338419183a14e47cb83b487ef02441268c7d06ca3824633841900ea30cc73b83f718ae069c6054e779f360d92605c08118150d961268365019a2fd272fc52d15052cb660e8c7d0bf217c463385570cd714e454143658122093463e8c6f082a0d9462b8c1d0122093463e83f718660a74299c075037e0d845fa82f3033a397a1fbc075037e01fc60e825f06c20a840e281d105e6302410a82050d8e1cac34d8fa901690d96048824d18fa105403a81a7054602d434a87750d9a30741b28c330b060ca40e5825686cb093460e809118fa105403a81a7054602d425b83f7188a086c1b285b90a6631d229bc5811bb514ce0df81fe86cb01fc15180b50d2e1d943618b531ca60d94130825d038a07f410285370a6639da1fbc07f0d2a1dd433386930ee61a2c126807504ee096c12f8b9504c2071401b83c79f5a02241e3816782ce0052126cf55037e093406680cf01a23ecc1efc16d17e50936772809107be316c14e8f551c123e040d48075016a1a4c34b87730eca1c247dc866b0d861bec04081bf09a63ed41fb824d07ba0f84012837501823d5c21885a10b3a2cb2335cc5b189a305c3358c3e9f7302447c0807503523b941ef8c5b053a02d434b87650d861bec34987730e123d5470481bf02da3ee470481bf1f6a0d746264fb987ee31927dbc1bf06ba304a0b6c08102d90fde14e81bf1836314c0e5853906c20bcc10643df81223d5477281a900ea0ca432c83df018a03447ce43df9842072c14d80811f0202d434986950d2e1dcc3ba87650cfe1c2436686fb04a23edc6248c6104ce0e1c5cb83f707bd3ede7048c6b01023e040df8fb518f205b6071816d07c13ed604084d909a60ecc212837507c6) (ReplayFast.packedGroup 6 0x30341958f8916a201d40d380b50d2a1dd435586930ee619fc0d3802500ea2d3c5c0832902ea000c5354b819c121a543ba8703004a01d45c08fac981b00940df81c90b5e16cc02f8529057230341eb8c0e981b069c03a829f1727087c5c8c0b50d261dcc33f8067000a07f215cc07f04b60ae406041719eb60f4461383e704ee2e32003ce0918a2009403a864d0c960dd4003801106f2019c0b88c4b042a05fc60080571de2100c1d54b818cb231bc61983d104ee0f9c5ca4b51983a19646104b4f8d261dcc33f800714d7087c03349c9834e01d40038e7f00ce30ac10a8f6118050a0601280750bf217c41d8840b03920cac2ab828118ae304c62d81a90a7202d459086930d2e166c3b987650e121bec21584d507ed0a061d881c90656102c03a81a7050202d2348cc0f04ee2e121ebc32914b90a0620583b103921a5c3b286fb0d2a1dd438186930ee61c2433f8691050202041ee83e107c60dd4213859d07690a0620583b1004a01d47cb83b51e0614e41eb8c1d17ca16641404691883a1934283802518fa2fe47d684f30d210fde1d883b3076e0dd41be8e631e0631ca045cb8d04ee309a012c1bf004a022c06180cd018a2fac048cb8100f63922045c08b012206fc27585fd0be238d41b0408b87ee165c0458025189a29ac7048f4c87ef009462d83df012200940df84eb09ce0fdc04584ed08e201d46098c4d18762fac7048ec71eaa3ccc0ce8c511772309c4e483cd01da072c09a86a10d4a1dcc3a886b50da2070c0b48256950b129c2464a6d8e1210aa535c32b1393022c04881bf09d611c4012807511fb31347638bb911a703b40d2842d816a3acc09a43df837e0d721ecc41d037e139c275864d06ca072214bc065000e0eca045c08b004a024403a83d918b6106416482970df61d9434b80b5033a3a745f543d987b200941d881bf0bf217c42d785b30aa617141ae8c5287b3102c0458091037e139c27684eb08e2009403a816318b60a5c1ef816b016a23f41ec43df8be20ec42fc855711a62a120b1c40b0b5e16cc2da852914d9022e1d88025012201d40df81c918b610644e48a6b05921bec3b28697016a067404583df17e1022e01283b10392316c20c8075037e2724535809105921bec3b28697016a058c0b5819d0dee1dcc345815f0c9a0f14216837b010600dc04583cb032a23ea164c419076206fc275847105920dd41be8e631e060eda535c29d05420cac6078c1b00fe038c72442c988320b224e4c0250762072462d8419012206fc27384ed09d611c403a89c907b229ac29c8b4f053a02d40ce8be494d702440df84eb08e2139c27680250762072462d89c907b210642f885f90aae01d45358a84969f0ec4781853901020f84607803104bd2a1620c8ee914db0edc6f6842a87b310641d886930d2e1dcc3b287090df610941d983b707c60dd41ec8f02939300941d881c918b610642f885f90aae02440df84e709da13ac238807506fa0ecc37b86fb0ee61d94384869708562724535c16b016a0a847db49c98b6a167441848fd8d2e1d9437d86930ee61c241be8ed5076614e42388c1109c616e476f48d38a7239dc60848319dd22a1214bc29705423042341c64d0c96020c1f3840314da16845354025812206fc2fe85f1068e009406680cf018a03445f4837b06522e0403d86831e122fc45f78be500be3b1c153830d175e2fe437ac2ff0d97160c50d4683804a033406280d11702033c5f4837b065217e42f883b1039210b47ce85571cce306c29c8a62885b0ec42fc85f10392155c5f88bf917ca160c335437b97ce09dc5c04265972609dc61741cf987209dc5cb41c98bf217c476d41678d561b3438181c8804b059c14d8329039e20c44e4808101220f841c38e0918ba2d3c0df84e709da0dd401283dd07c60f1412384cf00ea057c326864b182e23f42cb82a7187e0994784808304ce0a2c5f781950306234a132c21b039600f4033867f0d021a0c3b987750eca1afc36586f50e16081c12b8251074210b428982650ab60dea47ec08107ba38241e2815f0c9a17e42f88e4b0aae103c7848c65010610bc7cc81951f4a23f24e4c8310122073c0b383290536106420589c9168f02041f08387004a06fc27383dd0652091c32582a7168e399c217828b16a22994157899096a319340af8ebe968f0a6c60d8c4318be086c01e80670cfe1dcc35f8f18939302040df83dd00ea057c3268def1f3a2fe40ca8ebc906302440df81cf09ce13b4275847101020f841c3837507ba0f8c70481670536069c03a80b50d261a5c3b987650d161c2437d83b318ba00f41e38c3f084a3c24133808c878f02041f08387004a0f74325816d0182036c6fb41cf82ce0ca40d3809100ea06fc0e784eb08e209541e38c6300be3b1c5de80ed026a1a8c3b286ad02de2fc40c1836b1722310403d8b82878f02440b381cf04aa0ca420a83cd078d10c621880c0878f20d441881bf068e17f42f889c9054e19c41e38c211d8e0bfc1868a1a93930d1c0df85fd0be2272461f836b17dd0a9e2fc85f10b5e16cc5c18c0c84ab0ec4208840b0ce20a9c63641cf82ce0a6c0d3809100ea06fc05a86950d2e1dd43b286ab0d9a1c0c35181cf04aa07246318ec71e4a2ef212ac1cf02ce0a6c03a81a7016a1a5c3b286a3012206fc27584711f7209541268c631d8e2ef2214c1bf09d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c8429c835514f10f4e2f885f90762155c3258c1b0ba231e429c83f716450a561eb8171000e01d414a87611f1e02d434987730cfe247c3bd8c4d1826086c0e583d31bce238c625477b80ea02d434a87750d9a1aac0b880250652209c0ba8173001e05fc128826104ce098c3bd8a73816a1a5c3b286c304363c6248fc0f107ae01d400387611f1e02d434b87650d8605c40128c1b18a6086c5a88e568ec30f5c14a8007037e0b246268f55184d0b2601285fd0be20b221ebc1a7033a2faa14ac29507ae001c7c78171004a01d405a86950eea1aac366876118260ca4413817502e6003c0bf825104c2099c131877b970a3bcc5fd47618d2e1d94361821b1cae3b6417985290a6216ac2e2834b18b10f5e07880250bfa17c462982c9860a0d2a14ac3b11f4e05c40788c1b185e314c14f807f04be069c0e28bee82e30f7c00380751876069c0b88c49054602d434b87650d460a5461f8c3b1892069c3bd8c10852b001c61d81a700ea05c462482a3016a1a5c3b286fb18920b245aa4171800e30ec0d38b4b004a01d40df8f57182202d434a86970eea1d9435586cd0d460a5461f8ec11eaa1d846118f6302e2311214ac00701e2310c1d88fa681e300940df85fd0be203c4205840f08122d3c72583df07ae38247638c5118320a5460543d7881610240128c4d18c63ebc1eb88c8852b0c345de822d86520bfc50a40f19d3a2c9420e80070c9603c42e8822d004a06fc5a1891f034e069414a81a8923f03c41958b25083a001c32585d1045a009403a8a7d18b6304c53985b91702086c03f85291ca607f4130891e94fb03c4592841d000e192c2e8802518ba16e41a68a7c98bb03c41958075016a1a4c3b9867f164a308410d8c0d80ce00145f74a7398b6313461385b91c1229ca601c65918392fbe03a80b50d2e1d943618025043608145a8c2f306952d0e2fc85f118d6155c5c04b25800e03c41168075187630fc62481a7054602d460886970eca1a8c3bdce4d0ec306fc275848708e23ec2078c3df045a06fc07881a7034a06a462682959d8e2ee2078c22d083a03c40038075037e0a546268c131eaa0a4c61381cb07a616ca14ac2950b0b0ca45a14295800e107403a822d01e20a5405a86970eca1b0c59281bf1eaa3b92078c597000e009403a81bf0c9630ec61f8b4b034e38247aa8c4118463d8c6088f57039629ec1e980b50b0a16ac53c86950baa187c3ba85590a761aac3a081750ef603cc0788760845b3a7411643f78b362c82116c41d000e192c11685d10762009403a85f90be20cac2ab83f7016a069c62d8b8118750fde1d885f10bf2155c20e864b0ba206fc34986970ee61d9433f86fb07ee11c42758b5516a22e062dc896e96a32d446104b5598763934624422d8762001c0128f35129e08b410f8c1096a3086c0344b43804a2972592c075016a1a5c3b286c30d2a1dd435586930ee619fc0128c0f184e086c0338003000a05d41a4820494e731442c18b2494db311423b8bb692df2c942d08b22878f31d463683c709cd2576279889091fb319c6198c7d1c120ca45a18c6e82c706fc27584e708e213b40b1486d87ce21b244bca7709aa29ca0d4c1a70352315a35ac67f00d1001e1ef80068d1b001410246579d6202d20b6c2991cad001e003816d18a6038c01281bf14aa316c1bf8c4d00be382462883d1818201fc4ae889c86ff316c60985f90be20ec429c8557112e2264060416d800e00940df85fd0be20dfc1e8853302da10a41ecc02502be19343388c651cce06547cc890482db06fc1d884190ce205b463c43d187a23e0463e8419082a25bc7c443d1839216bc70485c918ea104c636437f834e01d40df837f0a660cac05a86970eca1bec35183d105923ee41bf81a700ea06fc0128533065602d434b87650df61a8c1e882c90d261dcc35a867f09ce13b42fe85f107b210a6763830d06950f665f781c304a605fc0c18c031de22e3a1e8c1bf09d611c41fb842886ff069c003807506fe2d440d38075000e0dfc19580b5004a0f641d88e0907a2195c194868d14f5195e02f81bf0cb231d4619853581c627221e8c1a700ea02d434a87750e061b34355802518f23eb472580e30652072c73f83d1104e05cc12883e3010e05fc13080a1172d0f661958025037e17e42f885571f120f6429c8897164229e419486590b3630cc15c8b2287b31a543ba86cd0d56069c012807518fa2d547d68329039605cc0ba825114f2195c07980f1068a14d46ed437f837e07242d7805f0b920ae460d8c2f053e072c1bf4171839629ec0b9817504a2161432b80f301e23a3a003c00702e2102c207840907b2392a0b8c1711826001c0128075037e13ac27383d908e213b41958c5b11fa17e42f883b107ee14e42ab86f716421dcc2cd8a6c94d71dd43814171800e06fc0b8840b081e10242998e4a82e3001c20e81bf0c9a13ac273853306560d940b849c980fe03020b8c1bf09d611c42998075034e02d434b87650df60fdc34a87750e061b3435586930ee61c2433f84e709da305c635842507c605c4631828181020f720b8c02500ea27241f38f5b171e09dc6154007883a009403a8281169e29ac62b8c13189a06a402f8e0918a22e041958c5b016a1a4c34a87730eea19fc3558703000e05c25c0c1bf0b5e16cc15c8529184e0a645c94b4f881a10243294a6b8502) (ReplayFast.packedGroup 6 0x30c2e28025042b13ac54284e6804b3d5c1d880070be217ec0b88491004a310460c8bbd18de086c23b82ff1279009603c8411004a30bc60d8a53188505ce003817317b105d60d08bc682e703c40038bcf000e2f2c10d837d0762001c79685f90be216cc2d78f350aa617145ed823102c70f2c4a740f1800e3cb40df80f102c62f4c62d807d02fa00bc34e817502c7001c0df821502c6020470483e117ae00bc0be4163842a03c40df816302e50c065e28c39184231ac0d582ff03960f4c35287510d8a083429483be85fb01f40df817d01ce39540038f2d00f210542c18c0f176a0bfc09986a50ea21a6405a80cd17cd0a9e003817100fa06fc0be80e71caa30e463e83d300ee3e0435287510d320f7c05a4173800e06fc5eb8be107b2017c03f8b8302e50856078832b000e06fc15384eb08e216141e2808107ba0f841f18031005e0dd41c38e3f17aa2f845e58f01007a10641dc86f70df21bfc3b987750e561bcc33386c707420e7c12f80071e5a14445a28ea9179a072c76c8f23002a088c10a830105fa11147364585837e0a9c275847109ce0ec4078832b0be217ec2c28e55150916161d88671000e2f845e58bd907b214e41be8f6107722f2437f81c7042a1cac3638206854f03c40df8163054d10a603e81bf02fa039c72a800702e22f147d08c2105fe3c541efc0cd17f1058e326816287b3001c7ae43d78cb2194a1e9cbc5070230821e3c58317690e0617f813286f330e429c8c0e854f001c5f081738cb22f72078c007037e19341538a55000e06fc326817301e2295400381bf06f60e040e4837900be2e0c5a743798b5e171c2d9852901e229541bc8007037e17f42f881c900be2e0c15c817106960c3472a8bcb17be0a7c1118c4687030ec40e4437b8c9a192c03e807b01022dfc201886d17b10d5e14f8c0e81e3001c0df864d01e20a9e0b18bd281e3295400381bf0c9a03c40b9cbdb02c701f40bc817d004203dc16480c081e329541bc85af0b8e16cc29481730536091c0038f2d0c9a192c0e48e0901e201f403d8bcb17b22f7c20184090796088c40f8357188d03c652a83790392382402f80f10b5e16cc2948173053601dc00381bf054e05c45a780b50d261dcc3848163172630620b1c5b514aa0de40038f2d0796109a078ca5506f216bc2da85b30a5205cc14d8077000e102c0b18171016a03c434986970ee61d9438486fb1d96109c5ee8c6f07c601f41ee4379819a03445f9417394aa05ca164c0db033109961d982559d1a19fa0bac007037e2f4c613807d1d9105ce0b98007037e07242d985af00be0ec429482b91d3630bc5e68c0f00f2102403e829f170605c45c94173818a034413240f1800e3cb41e580f082e306ac0d78bc11caa2f72078c079004a02d429486930b5a1dcc2da8c06812330b47b08c04804b01e43398ed4800f009400380c5019a030c0df8090804b05d40b980f118b606fc0128007019e03140688171171a399c6288583157d089e6098c5b0bf217c42ab8c4d0a722c820bac58502e7001c06780cd17d2001c06280cd06f505c66218c5318f20994194865914f6160c1e340f1837e03c452a800701a2033c0b98c3b065200940618ed300f6208c06040f1800e034406280cf1886314c2c28264800f0f7c0b88007004a05d412a81ff01e20ca453d85a5044d03c60b8825501e23d3462d8e0908320f6212ac37902ea05c405880b3037e095416483811826315c626821b09d6121c2388bb901da04d435086a50ee61d4433f86c500c63b6401e852907a509561eb837902ea05c4012815f0c9a104412a8c5117d6399c0ca8b8d0306241212ac171082e10440788007004a0ca42148b4704a910a6123864b18de399c1458b9504ce264a1ebc17502e203c401281bf0bfa17c4629832918360f5c6328e0918da104c5a08ef705fe0c3450a43d782e203c4208841718da2d1c63a4379800e30ec0ba8171004a06fc2fe85f106f230fc7608413085231121bcc17101e2001c208841718822d1c622417582e203c4003817503fe0a5420c841507b228fc704836b18a10a5662d822786d62fe20ffcec3189105d60b88007037e05d461381ff1d360f142098c0b186507fe4648f9a82eb3ebc7aa8f9e82e7310c0ff8c2282e30f7c1eb8171004a01d414a832b016a1a4c34a86970ee61dd43b2867f0d561b3438186c302e6089c0ba8c4d1826316c704821b18a23b647ad852906f20f4e6f38c4a82eb0094078832b07ae01d41948a7b02ea003c12882671e120f4c78d8c2087a70f5c03a8025065205d4001821b00c5089e0788007037e089c62981ff184d089e0b983d700ea0a5419580b50d2e1d94351822718423ee4601422787ae0a541958171043601d405a86930ee619fc606417381e20f5c03a8295065602d434b87650d861a543ba86cd0d561a4c3b9867f02e2001c01283b107a6089c0b983291826316c10d85391db105ce2f885f90aae001c012807514f6209c0ba817314f2003c075817f0b4209445d58c6104c2099c02a8b9701ba026a113c5f1052a17e41d8855706560f5c0b8802500ea089c6098c2718b6086c03f8539164207f40e2859b07ef09741308e52844f0a541eb8075065602d40b883f7044e303a1fbc025000e03c414a83d30be217e41d8855707ae01d419580b50d2e1d943618171037e086c0ff83b11872)) (q (ReplayFast.packedGroup 6 0x2d242fc85f11856155c1bc8a19148a2934153c327064612dc32a853684f717f42f881bf061a001c326864b14aa0a9c3718bd317b22d6c5e58bad17b6016c06f82ff018201ec13d837a854f29540df864d054e072402f83b106ae139c1b284ea86af29542fe85f1061a1934325822d01be030403d840306ae31447be8c5310da2e321abc3290ff6209c41a881f1f1a0f2c17f8c18845b17f42f8830d000e2d845ac8b671bd208b2153ca550bfa17c418680070c9a192c5b18c27185a303c5da805b01be0bfc060807b101e201c13dc403079620020dfc1bf04f60f1c1ab8ec707620a9c06f805d073e31447be83d118b50e7e76383b1078e0e7c1eb832901be01742c1883501810e7e1948ec70762037c02e8f8b104e03021bfc183172d0d5e2f885f90aae0a9c06f835718a2304c6268c5b06fe14e42c1839e86af17c42fc855706520d5c60c8c6318e614e432c8c6f09d60d440a18a1886af0ca42f885f90aae193418084e709d6120428582fd06ae160c5418c69182e14b460f43578be217e42ab8c2118d632042988a6286030ca418085830cb22cb2180c5f10bf2155c3268c6b18fa12d418082fd0a0e0d5c63c43c79e761b8a1dfc2f718410e7e54181691d06248a0b3cf6902cd0d5e194865914ee13cc5fc43018652196453c8c210a62320217ec23b0b9615ea153c0070bf217c45b08b6716d62dd4194858314f637a476385570cd62da213dca5500ba001c326864b04f61b8c5ec8b5b17b62f1c06f81c901823b1c03d837b0a0e2f7420183cb09e621c213dca55037e05cc75481c90b663b1c294854504f630746378bf518ea31ec0e58409052b088406a81fc84f729543268ec70a0e0ec402e800704f637a47be84b501be0ca46368bf10866030213dca550c9a3b1c283805d000e09ec1948b6718a62fac06f84f31122030213dca5500ba001c4138a77112e030424180df16de13bc5b6426598da03545f8423198a603545f541ff800e2d7406a8b6c837f30b40df8c39082a001c5b180df00ba05cc7548be703fe02d40638e69170d07fe61c84150d2e1d9437d8f951d8e13ac615847106fa0de41dc41bf94aa30bc0038b6301be2f34616805d0c9a2f9c29980c10a0e30cc25a895c82e705cc14d8299182505ce1ab8c2681e30bcc1a58093096a0bdc60e40a79eb216b2033c7510d3d00967d78bcc800f3a7400381bf004a2f4c03e817d005e386c0128c13000e00944a38067033e2faa033c0f1004a30ec003894717a601f40df817d01ee2e9c1cf8e970cfe1dcc3508693052601e407380b5026a104c23884eb18ad00960128e0901e2001c0df8173014e02c40b884eb1cc60f742388375070e39545ea8bcf17ae2f2c01e821b04ca019a0b9c0f11eae009470483c5000e05cc7608bd7182e033c72a844482e703c40128081037e396c7ab8173078a001c5f08bcf17963c0420c80cf04362e4433281d18016081a0b9ce09000e06fc7d78e63005e0e1c71f8bd5179e2f5c5e58ea9179a00f4067821b00ce19fc3b986930d7e02d476c840b0a5214c45ed85ab0b8a2f7a012c173004a03c419581d11caa0f74078802502e60cac0e8839f1caa07fc1ef8ec083ff009419580f102e6074472a85fd0be20c34118827b03fe105414a427b9e96098403c807d037e05f4073817902fe0e7c72a80b50d261a5c3b987650d1619fc35183d3054e0bf45cf8089170a018c13d8f3085fb01e405a86970eca1b0c34987730db21a2c13080071e5a086c15a8599069607f410583cb000a071c17f808d176209ec5be42a7976e0e04608423180fa06fc0be80e7005e008472a82fd0601074600381bf17c20f645e78bd917ae2f2c03c841503a206ac0b88ec71759074610d80cf00fe001c79680b50d261a5c3b987650cfe1b0c0e88bad05fe195c1028599038a0fda0e8c21b019e001c0e880f51d2e2e6a0e8c05f00fe001c1298063179200d401e81d100660e145ea4175878e2f120b9c02501e20cac0b98e5507ba03c4012832b02e606fc2f88e55076217ec10a8025065603c40b9807d1caa0e7c0df817d01ce0ec433883e1016a1a5c3b286a3077e0094078832b02e639541f0807d037e05f4073839f076219c40ba82311e96098415343e18bf617c41d884910bf2155c03c8c73177a31bc781847711150a9e10d83b10be217e42ab84291ca614e477483490cad08c66208f77176e29b403c8f1482eb05cc1cf83b10ce208c47b282a7188201dc0e58f03121905ce1d88671000e2f845ec8bcb02ea14e403c8007179e086c06782f70cad009601280f1037e0f8403e8e5502f205f41cf802101ee3d5c0df864b0b6616bc06081730baa15642a28b4d182e0f74222cfa9177505ce326817287c33d5c00381bf179e2f645eb8bcb019e086c1f084eb090e2eb40d58fa287c3001c0df8bd71eaa2f3403c8bcf019e05c45ee88cd14e505ce06e8198804b05cc72a80f10bfa17c4186802487bf30647d48bbc87bb06ac0d08bae873f03340678be884630df420880791eae01f40df817d01ce395405a86930d2a1a5c3b987750eca19fc33386a30d8608c41cf83bf97663c4c09a439f80fa06fc0be80f701ce39540e5801500722e8c5cc821b05fe395a118c07d037e05f407b8c2317423a5c607402580fa06fc0be8021005a39541d885f90be217ec2d985af1e6a030412f85290aa6) (ReplayFast.packedGroup 6 0x17c4042830d004616cc29485af14aa022403a819b017602fc003817302e206a419481c917662d8460d8be501da011420480d5016a1a543ba86ab02de05fc7b682b700dd072617b81cb0b6614a452a80bf0c9a192c078820d07fa1b0c1c280510eca1b3c12882611eda0ef470e83ac835301d40cd80bb017e001c5b18c2f17ce303c5da80450812035417f83df0cad05c6326864b080606540d4832901e206fc17f8c1b17ca05c45c241bf975e2efc0b88b7c835330bc5f38c0f170e2ed41f3818305fe23b2042c0230b5e295405d80bf017a06ec0d48f6104ee096c12f82b7003601bc03a800716c22d5c5b88b6d16ba07fc5af829f08260f9c04241a9804606ec52a8089076201d40b9870f0352072460e81cb037d072625a834a837f06ec2d985291ed629540cd8e4f17ea31d414a8c7a835319342838c2f17ce3dec61984f314860d5453b417183060f9c47b40f1943628541e58a12811301d4011819b039219c4195808918a2304c62d8c4d0d720df429c80f1177203b40b88583184e022c7b08c01007e005433387750d2a1be405a8ecd018e3b3a0b8c0f1177217f42f8830d1826072462d8c4d0a7217e42ab8f0a81e3304c0e48c5b189a14e42f885f90aae1934098838317d612d41138583184e022c13b8183032a2462044c5f1004607242fc85570bfa05c4078802303920cac2f885f90aae19c403a819b017a19342fe81a9061a0c0410a82471ec209dc12d825f032a09840e2822d05fa305c5d98be50d222fec1be80ed030600fc0638015037e022217ec00705fe2d645dd8baf17622df417e8539018e2f0c10b81fc845b001c191822d182e2d8429682fd183d08b6191822d05fa31a2191ca19148a05a4478422d800e2da45ab8b5d0a72060c47842158be217e42ab81cf042a0bf41168c17181e307c19485831cbd0c062f885f90aae001c3268b7518422f1463582fd05fe32042988a19148a3dbc0b48277032a23c20d4c0f10be2008c0e485f90aae17f40dd82b905fa0c141a584b5183a0bdc19140f18be2008c0e485f90aae17f40788171983231cc7818167061a2ef417f834d1431059e0dd8f9281e3008c0e4832b0be217e42ab867100ea066c2fe80f1061a05c4041827703520854116869118362f94194858301aa059c53d422d85fe0f641948bb4842b0d5c19486ca839f001c5b1832907a106a66108bc51ede0bfc50841718be217e42ab86710c9a192c201819502e206a460d8b8517ca0f9c341818306aa23b20d4c64b0c9a100c2228433085105c66108bc518f22e5c0b882ff07ce0ca450940f180460724195867100ea17f42f881bb05720c047ca8f61060a0d2c25a8c0918ea2fd413b80f1172905c603a8c79039e168c5fc80f187ce032c042c03f1dd9008e042807f04be008c00380f11ce22d6a078c08500fe097c011800701e239c45b340f180ea0854042807f04be008c00d825b04c209dc7b082470bfa17c40d3832707622e0c1cf817101e20c341b284ef03520f5c63941a98c9617343268403035212dc29b822d05fe25bc60d85b7183d14de21485338b423c1225bcc2105fe12da277c0df0046006c1e9436581be17e42f88364896f31e40e78f8b07ce28d20b8c00702e22daa078c08500fe097c0118327170609dc32685fd0be20c140a581971e5603c41f04171800e2dd420a8170888b0bfc5df8b7d06aa1a0a214c429148910ce29c8c65171e0f9c2d08a38885329341e58a36864f021403f825f00463d8413b825b04c2085403a81a71ce210a2191c4b5096e31f45a98c69149a28642c08327064619546ed44298ce2001c5b5839f02e10f861a688e8873f038c06042b9800e2dd413dc65916e10856042807f04be008c15c85ae837f3e0c34741a98c9619342018f8d177e2df41f38a6906aa28d20b8c00716c22db45af8b57053e00fc1f380cb011b3bac04640858bf217c40428171078e069c0d281a918a2304c6138c5b17723b1c2c18557189a089c29c816b150505c610a8bd3035605c40df8bac842b069c0d281a9177206fe76381c8810b05cc75480070bfa17c40df830d04f60f1c1cf8215010a2d9c6288c1318b62ee406f858305f60f821fbc00716ce0ec402f8f7d00de011c0228eab1e56246a1f0c0ed000e2d9c1d8805f1436291c0b48f7d11e613ac755847102761a943a886c51cae0f7e107806e810b17f42f8830d02e60ca40428c19177a31cc0e580ed05fe286c32c85a118de083427586c708e21cac353813a810b17f42f8830d02e60ca41e880df010a0efe17b83dc849b08b447e8659077d08b625a8f8d05fe3072042c3290ff6285450d83cd096a05d42c183cf01da308463e81cb09d611c4126813b0d4a1a8c3a887650cda1b44356801504a205bc01a808504c205fc04d8b96842b0e7c13d85fd0be206fc18685f90aae08546288c13189a316c5dc85390b063c2a10ac5f104f617e42ab839f078e17f40df830d0652085460c8bbd18e63c0c17f8a18842b0e7c13d83c7037e08b42f885fb04290f7617c8bb287b30bfc5dd8bc502ea19aa1e9c23b00dd0f460038b6116b21bd45ba422d860208b21cfc27b078e06fc0b9800716c6309c6168c0f176a30e402d80df01da0bfc20a8f5309d611c4126813b0d4a1d443628be7018e2e1c022806f1be6083c1bdcbfd06f3071c102436580de08ec2a743579872))) (q (q (ReplayFast.packedGroup 6 0x3d5c063807d02fa039c07b80f117ca2f8c5ce82ff038e010410280151e6e1b1a078c07d02fa03dc0d58f571caa029e1b58c1117462ffc7bb81c71cf6029a063ce551e0d0216003808516cd02260698079011213d47428692814f03a4099409180820052045c0231caa057c2fe85f1061a25cc0038091128e2d9c6288c1317d6067c03c80f1041e08d411d8c0118b20bec0e38173048e3d2c04582b7018e029c1958c5b1e9a14bc0fe417380f2304c0b98c271cae160c3638c5b0e56295434d8c5304623a8a078c00716ce2fac609815f128e39542fe85f1061a01f432685eb0bf603c413b825f005a38fc0bd81b70332315c0a88c550c86141424582fb127e13c452440f180f22fac0af8947033e304c72a85fd0be20c344b98173184e160c62d8a5518a608c420480b50d2e1d9435186c305f6085409940918046057c72a85fd0be20c344b9807d0c9a17e40ff80df0122096c11d854f01e23d2c13b825f056e00b471f817b036e06640ba81510a0a10f20bac64d0c96100c04981be81e317ac0118e550bfa17c418681ff04b608ec3208091046a083c19581cf04f60a9c0ab822d1caa057c4b9864d0bd617ec0ba80f103560be4126842f052a06641fc846d096611c409c86a50ea21b1472b837a854f057c4b980f71c7e06dc7b282a70b0608b2153c36917f109ee2fc85f103fe08ec2a78235041e057c4b9827b037f06fc639427b81be09ec72a815f12e619340ba80f105f2093414a819901320b0a14ac1ab02f23ca40db86a50ea23d943628e5684f7192c7a38265851a0b0a12dc0231caa17f42f8830d03fe006406f825180b601ba00cc04700fa193400c41bf8b3606fa078c17501e20bfc6078583184102460118e550bfa17c418681ff14aa0244107823b014e0adc7a581cf804639542fe85f1061a05cc0e7822d86d22fc20e7c34b1caa057c4b9864d0c9601e41e681cf1d7606ac17c80f108063d1c1268e570d8e1cac116424d86d22f92116c69b0d4e02d409980e9173a03545d441cf86d22f9a048ca55004639542fe85f1061a01f4326864b039e091c13b84031ed616bc04880939d760be407840919832024c0488c70839f008c72a85fd0be20c340ff80df00b6192c11681cf057908b60118e550bfa17c418681ff044f01246f94215801e394410641ff82be25cc72a807d000e2d845b58b5d16b20a7c0d082ff03fe2dd42c18b6304be00b471f81b704f507fe03c800714aa2db40ff8409016a1a5c3b286c31ca208340e281cb04be2d8a0e7ce810519072608e8f4e82df034c0638b88804705bc0118e6481e30d3407841bf837e0d545448830837f14cc52741a980fe192c748825a82df0d9c011816786d22fa2065c699016902262048f10810b001c5b2800706d62d72011c023017a02ec0cd808517a62f645e58079053e02241e38be11ec209dc12d825f082a2f245bf8261003600fc065808d018e2f1a065c00716b60f8c1f38bdb1bca0adc21d408997960a7c5ec8079033602f41528a550b662fdc5ed8529081202247b0827704be2f245bf81c5042e032a044cbd914aa2f6c20485b30a520a945fb8bcb0336022406a8bc681130a7c1108c46810b008c05e80070bf217c4044808516ce059c0b781bf184d032e06581fc82df02140b38c5b0046304c628800716ce02241d880bb017e17f42fc85f10b0605bc1868bb9035224ec0e4804507a6153c62c852f1e1507263268b8d032a060c17d88f283532ee47be82fb148d05be62d8c13000e2d9c1d880bb0bf217c40dd8f7d07ee08ec2a78c590a5e2c820b3c085000e2d9c01180bb017e02f42d7816704b6097c15b801b00dd059e0428c5114aa314c20480230b6614a47b58c5918261ae403a819b02e608c411081fc810b022401180bd000e17f42fc85f1010a0cac0b78b6b1832059c1868bbd05fe06a461681bf84be00c40df41a9983231cc03a819b0bf217c419481cb143616942cd85a1143a2864106854f0d8e172c395826512d9059e042816f18e6059c011416f810a0cac0448023017a19342fe85f90be206a4186816f1ec209dc12f8195006206fc03a800716c22d645ba8b5d16be2d5c17f8415007e060c06388f31dda0f2c477416f804605bc2fe85f103520c340428089017602fc32685eb0bf217ec0e781c9008a0f4c6f9854f1bc6379c1e082eb005e11fc2338157025e05fc10a822718423dcc5e242158bd617c43208c3517fa30a4618851f15a507262fe85f1061a19340ca81c906520854113c583131d08566108bf9172e2f1417f818311d1072661c8b49181e2e1c5da8be705fe060c47788e9054e23ca0b7c5fd0be206a4186808501120ec401180bd0bf205bc12f8031057206fe277854f1bc505be7b28329049a05ba0d4c08501120ec401180bd03760ae474181bf0036011412f81a8837f02ec05f85f90be201bc0a0823b0a9e0f020d4cf65065206a447e865911f20dfc5fc41a9896a3e2c5fa8b950b06060c47d416f943628542c18f8a810b022403a8023033602f42fe85f114aa3dac2d985af0a5216d40428c1918e20a7c0b7830d177a03b417f8091039605c6768820c812330b4048825b042e0adc49b416f98da0ec40cd81bb17e209946378b4f091d021652a864d0bfa17c43258085061a05bc13b8403032a05c41ee82ff069206fa0b8c34b01e205a41f0416f8bfa) (ReplayFast.packedGroup 6 0x1cc23a3c35510351d0e03d87430e571cac689818519c51d1618a87fe8e8701ec03e87318e6234ba39dc3651e851ce60b48f3e889b10f4201432589a612ea00fc73b0c0e009c05e87390292387440d801f00f601f4226873f0322041408e832510061f5c404880708860cd424d8682864b181c18887e50fc61fac3f4844309360f2419187f1010201fc03e83cb1b1a3534192825e8e7f01ec03e84c703291cee01380bd0e72052403d807d032204743528817061e1fda39cc07b00fa05340c846838d061df2355c6ab078d1cce1cc8e028e6334340c38cd48e5706040c18cb68e4f050c22781791bce1232277c5a10cea1e2438d41d9849613ba0ebc1d703b2181238fc539076d06be14f81af1dc51c6e30f865c8e2b159c56b470f8ac21574568470d8f0a1d9a321c4c7093e113c32147098a220f521f3c3e707ca32e22d5c5ab076503b607480ed19551c1e07f8e3e8e07015c01946ff8a3218c430246fb836603e40a446f9833e3adc09c46f7864e1e3c39283010b36161c2ed865a8deb133404c81988de30dbc36a46ed8962191a375c33313951b8e28783be8dc316742df46df888212541e446d98a1e16741df853d05da1cd2367c4410d9d1b5e220849509aa38841e446d5892a13547a284f90da30cac3c746cf892a3d141e487130f151b3625884c70a091b2e08e81748cd7132c33546c78bee04940ba46c38bee05d235fc4c302f11af62cd865c8d3b0ccc34e46b9871a37fa359c60b04b90ebe30586ab079d0e9e1d3801d075d1ac61fa84368d5b037404f46ab8646097a352c62b1c2d1a8e3888737078217841e346a189b2130234fc4410e220f1a34ec34d06611a6e227817a8d333754138469784ba0c042c64695889e06a2349c2d3039d1a463198143060d1a3e2cd858a8d1718cc0a184a309151a1e26984bc8d071c4c1e4467383de151a094c12902ed19c61778e2c8cdf126c1e48105033117a62f486508cdb04ac0e7466b823e06a2334c2af04dd199e1a782708cc70c9c25f465580f201cc324464580f201dc3224653825605ca324c42107d9062603a8073067e07040c446458a221632321c12b0351190622184be83a31bfc7708e5d03a23b8a226c4cd089a030403d81948bd7014404e45e786fa09561da825500c5171626381988b57095403245a7808a02722c0c5930809152e11b8f78890303fc07b404b81be012c2c0438183560e02237c149090205720fac1f503ee0b540ba416d88de05b22a4c5490a9618122d2c4c91c710e462658650871f0e441c786048b470bfc73d806e8b0b132c0ca4581847609422a3c2d31c0d14de10f80688a670bec0994527802e0942292c5910519148e0de80c081eb03d40a445218a5237fa278c04904a113be33e832c896f081c00983b489430e146fe446f9dba0eda236ce79041508c617d823088d713240d441c389ea070a234c0310755074e0e981f688cf183c328446583a607ea231c16d1cf208c2230c0d904a1117e1c283aa87170e141d6438987160e243024285850a1942222cf1d00c510ce77d865a88530cac27b43f79cba1a1c031430b9cba1a1c0344303860617dc18543e184160f7e76e83b487bb017c2a343d9899e3e421e9c05f07a50e7e02f839e826b067c09a43d7833e169a1eac6090a490f4603c83d485d3183417443cf8c1611921e6c60b08c50f26305846084af01dc12b43c78c16117a1e1c6090a4d0f063048520877f182429143bd8eda1d8a1c1c76d0e850dfe3b6871a86f71db439c424d8eca0932115c773045509263b9824883631bc40d843658de21baa1abc6f10dbd0d3e37886d686971bc4358432b8e661cc2193c7330e4d0c8e3998714861b1ccc38343018eba1d3217ec75d0e890bc63ae873a84b71e1c12d42ef8f0e1d1a176c7870e7d0bae376875285731bb438f42a78dda1c3214ac7510dc109ee3ba86bc84ef1e0c324425f8f02192212ec77f0c91096e3af85e683631acc0d840158cda0052126c669002909263318014846303b474c422d8996387a10ac62b094107fe3078df8814701ec051409f80f6027a0e7c61305dd06fe03f825c83531844234414980ba052204ec07b0139026e03d809a814301ec050417d8c2211ba0bdc61108d505e6308846682ef184423641758c260bb20b9c61305e105be307864082cf183c32240f780fa05da078c07d02f5032602f83c0818f01fc12f40b5871a37f2053c0e11be1001e0038b748127001c5b84091800e2d82046c00716cd022e0038b72810b1d7436a406f834e0bfc7af404180be0f0a01fc21b1495008e17d8e74803300640458c4106ce314200cc08b1cca008c2fe85f11caa0c1c0458041041e02141df8f57012600fc00c81b700de059c046836b03362f945ce8f4901d23b42046c05b0bfa17c40118e55060e022c326864b0bf63d1c0d4840502a20a9c2458f35070a0ef2037ce5507922eda00cce550126006403e864d0bd617f40bc817d005a03dc0cc82ed013207ea020c08b010a008c00c805b008202ec03740418046006402d807d0c9a05e40be80f71c82066201fce550bfa17c41868079041e057c1248f5706960f341e783cb018e06ac020803f17d22f945f182ff069e3d24363872b0d3619bc05a80c91f0a03a4048403f83563d5c72a803f1e8e029a01fc16f03520dac5c48bff184609a401f808c8083)) (q (ReplayFast.packedGroup 6 0x13c04e4b61863627821b9c2a506e52ace24b8ab296bf11043414b5d873a22125adc4d50ef12c0e2208b0296b3134c77f4b578a223bd240fc511103d2d562e882b70af92d4e2b389e296a3188426c8efe969f13e4706863c969b159c56e46eb86761baa094c4c9074a04a23a5c74b06f620025a5c31514552d261e783c705ce116a5a3c62306a21972337c4cd0ed21c443374823842614f2392c4c5085e208a34bc7210c81175e1e684bf86461cf21f7c3ef0bae17642c68725097d0fbe71686970e2e0fba5a2c6310609238619f88e09687126c5644b418ace16fa473c33f11cd062e0e0818a965b143c2ad875c964b187c2ce865a964718a42a64b218b36168456b4ae789a613545734b0989322a72544c4d916112a1618d8ad2950707043bc478389b21e0a07ac0f502b529f61a68a8094f70c8c3b887f69433286456d4a798b36390a53bc60d021a1a0a472c33f11c929ce2ce871a94db00b40634a6986362cba52ac6090a220cfc34b4a538cea1da43fb4a4f8ace243a482c7690c79237e19d833f11bd23a624a89d691b702ec063802d01ed22ce24d8495156d228e79c865c90ff144434b4873867e0ccc46d48618936279242dc9c7062a2792237c1bb08dd1b662ad86d89093187c482429781a20a5a011c21f00451c9e25187268b470a7c2d1403f852600fa23ec61b08f91bde2cd86f690131844404471f88321c7a38ac55d0e29152e071854a8d43111c35043d982620f6241dc1b709cd1f2e26688e88f3b156c371467186a2388a1e9c0df07a5009603a807917b201dc0124101836e0402230c04508c1199e289858c8cab14e433243ef8bc212fa186c01d07b5013642d87df061a1954306807300ee1e7441d804d03ba09dc33383ee809b01dc03c8d5700e633c430687cb0ce20f8c43080a3009a2122430c07900ee01d469c807319e20634424c2e71a2d20ee3ef830d0c1a19543388e6a8f3b1f7c3e583e3050119c62c888b90ce2191232ac34107df1f0c2c88860861b0c343ef43ed884213da186c85b0f96193c03a807900e621cc1a18a4f0e961d3c3b5830d064e19541f783ed07321074424879d073a294c43f883b02f210fc25f888e9077124c41d88a31165294e32785069147159c3fb4849949e133c3e5807500f201cc3a78301061a0c9c3c6865507de0fb425e841d0b362124267864f11da228c41d850a8f3b1e743f888a690e701e403b868f0c1a19c241dc8490956213c1ce883e8f9720ec30688730b26163c3e588b9116a0d043388a4f80f201dc347483b949e1f0c2c9883a949f1834039807703ce0d0434c4a4d8ae61e12525c55902dd29263ab85be948f0bec51c425584aa0822522c6010aa50fde1fb820a94870bec3fe4a3f9ce6019207ac0f502b9199612a86649473071c1098204946f014c0974a35873a1c2223ec497088211f250ec4c30351286e0718508943316742cd8ad48ac7158c2b0856d12a9158e4ad856315b10b1611a80df058928564ee8aa1021a2422509c633090e0c224c9cad30ada254a4c7c39d129125ce2ad856715b11c3e569870f159925be73c813892bb071c14f82048b4f03642d349478a3600ca49fc6171b96196a49ec49b1c6124ee2a28dfe8203040471f48f7898e23da49bc0cf00c5248e028809a90db14e4436491f899205da48dc5010ca124660d68f74921b092c6e249058b3a14ea47ec59d06a21c6a33dc67b0c79124630185f7092123ee067821b052608ac216867f0006018a47cc2991db11c9e319872691ef16443284555853e3e8a2a8c5550be61542479c4c90d2923c665688ef833e32a2476c6170cb51be617f829f0df123a62c98099080d238e1a68e32919b0c4c3d742558026001412a48c98a1e0f0244bc6211dfd222e315816e910b11041e3413b841a39e409d44298cbe10a43c746fd8c5a05ba14bc6850dfa0a5a438c29303f91996332820690db0a841034445888a1c2a418c3950c09208e2538502903f097418085868e4b0c043924809889e18cc302480388a20eaa400c51107811fc626385068def134c37b85e10bba161c72c865a8def134c37b87f08fef185c31e445b8bc2116c1ea47f189a612e23f4c5990a26161a3f1c59301320a2a3ebc37b0eb11b7636e847a8ef7182c166877a8f0f143c3048dda8f0b18a40b747839a460bec6b747818962385a3a1c4c50e851dfe585865c8ef70d540ec4775873a0f023b9c1dd1c051d9619183c68b0b01ec03e85848ea7165c32e473b82d21cec13b47438b1e1d92352c7530e860ca4352476d8986127c34a46a580f601f435287428ecb020403d842f08051d7e28883be8ea701fc3a9875f03060614688475f8ea601ec03f8cb3030233823a2c44307911a963af82ff1a0e347c0c38cc8803f1a943a2801f1036009c05e814906b21db43b2453f8a7e18123b6ce190f461db43d18339059a1dcc1b2832f02d222923b9c33904ed1db603d807d0c1618345c58bd1110a1fdc0c2812517491d9601380bd0292386440b475f80f601f46958d09030e3342352c7451036009c05e81490d4a12a43af46a5903602f401381490e8a1a923b1c59105151d8618086e68eb71d6c12e46a58d4a1d7e1aa88168ebb097417883c08ea701ec03f807d19a634b40c38d0a8ea30c042c445e78822179a3a6cefb0cb9076619b81d88e6307bc146472b8e56) (ReplayFast.packedGroup 6 0x1952672c24b14ae0f2c52e4cd7818a018a599c4c902f925fe2ba864692f7182c33a44ab8956059a0c3c1851aee36c429c8db8830b06146ba852d1af10616298852f1b6506060c38185030233920c3ccd7030e34c24bcc0e11bfa00ac060456d9a1e060c68a45638ac615b44bf897b0ac225e24bfc55d0ace25fa395c3550e5515b62b2856b0ada2cca2b1c56315bd328e01583aa9943328c25a8ca083af075c0df461d8c3a186c5124d6b817610ea379c6f315bd354e166832e99a701dc03a8cd2964f06f4275451f964e14c46ae851f1b2d2c9e6a9851f1ad5070e06a81c295ef2c9c57b849b166936361c680409adf07441da8d57801a004c0fe4d4d9a46308c5fa44278812109a697c05703f534ae2ac86fc9a4714641dd855294f7110424b8a7b0791347e1698bf49a2f159c689c6091c62176c77a4d11825638aa686c1dd0a8d315e3098c568faf16f43eb83c09a170f942de4d098fae2d02683c3470609338e17e878c99c329cc77c879c848f14441788301048e0efa2dbc72d0f1213dc2db865a8ea318243a84cd581c2016c2914cd1856e07ea63ec419038e0f7a077c1691ea103a607780e9079131ee220847898f318042f9830898ef0b2c12d424797ca0774123828897cf075c06348e78676239a36cc61f0db100fe17d803e894b18ac2524581813216024aec4cb17cd234619d88d0880318b43c043ff8802193c1ff45ab85ee25721efc53907be21b214bc6c50d0a3b9a008c2971c0a04d400880030b5531d603a88d298e7182433a44a5894a059a638c1ef1c0d31be2568a1c98db0ce433a4c6b838213e22e6c5b30b991c3638687f698d3134c711440580f602042024145828a37fc246413d827a0c22633c6311765036606c809e98cb04fc1ae4b158c2e2c52631c15104853186318855298bf0d740da8194973f0f6c00c4b1d85b638fa583cb9f160e2c7262ec0c7051930ee18f8c3a98af0b4c37f426d849609b262ac5df0cbd314e1a6832e98a302ec21c4c4d8c2e38c2625c031005a39f4624ce6300310e4e1c983da988f180c0ba4c45817613aa58ac6211629301623b88d2972b30145ca8af09887288c514849b1465310621c85d48c0b18c46118604987f0d345084c3b863624ca2c4c2ef0b1111be2378152822f045c0194c3985aa0b5c0194c2385b2308a61ac1bb02b5308e16d8032960f13545834ae795ce308a618c34d0666197c79c833096eb2a2c2d08a8691d323a44ea48618636218222ac14316ea122422a8dfe985f050c1814c2b823a05ca614c6030609228e1a6833311460cc2613c31b061e28ca611cae909b22bba50fc351069a287a610c4c708cd16062668580983f0d3453940bf80ba02fc1ae8302983b0c6c4c24c1b8636278a559cab3154930662ac86468b1b091c2c64c178bea05e2609c4c70ca12c5630f8b148b1b0f142c64c118bee385a2c3c5110b0d303e2b5856712b1303618d89d896c7185c3b4878916c618f2605c39d153516562ca86508e97091c3a54bd597aa38b2604c351180f3bec5394c058886111c5764c0389a62f625f9cbf30fed30062ff84511765251e28c894697432e840194bff874605da5fec057075600c40fb447b8e3a11ea5fdc5e509752fe677e8e330f1e0cac1b7c36f09f11b7636e876697ef07b40f9803297eb18cc71a4bf397121da23a5c74b17c928d63048a3497e318f46ec875e95330e7454c4a91873a2a423bfc77f0ea92606310844709b2260432f4bef89b219c25f5c49516b92e8e2668ba297d30e641ea46f38c421bca5f1c60917c52f9e08f84af03512f96288858897c73804400475184ba14443a84be180be03025efc3cd097e200251aca350ef92d5e3048b5697bb139c2454bd38e262f4a5edc3c507320ff25ecc617067a1de45ebc3691dfd2f4e5e983c897ab1c5c25d4bd3820a05d25e8c4d516492f3e30f8ab0979b0abc2df4bcb85da1d52379c59b08650e8612486f307410c96221832496130cec19e898a90c3276c43089d4889b01ec04080b7089922ce5e588b316122aa25e5ca9f1596125c5564bc99bfa15425d4c4cb023e12bc5d481a8978f12644eb4bc58a2616642c44bc3867a2612494c33d12512f0626985a1079636da0cbc07d00f6065a5dfce6308092ef671687171b991bde1e586f6974b132c5d24bbb8ab21e125dcc11f03312ede31684af02cd2ece6fe85529763098c2df493f89aa126449f4ba5895e2e925d7c59b0b0e176c32e4bad8ae607fa5d5c1e70682380a5d4c5f51c752e9e56d8567159d2e9608f817c9747163c233492f84a2056a0f2c1e703ca24ba2f1c6770bc60ba25d0c6310a3618125cfc4d909a62c324c4c33d13112e76265811f02ed2e6e6ec863c96cf16845b38e590e352e6670787f68ecb1d9439e4b9788862e562208b0691a30cfc19e88d0952f0e7454b451d8a3a376a5c7c39d0d552e362d0861f0cb52e2e22186aa97130e743514b858efa0dec170845b1bb5294e2498a528a0713142814b8389aa196a5c0c63106112dfe31581668d57182c3554b7d868e3bfa5bac6330286122a5b9c42f0a0d2dc63168b688a0710bc2814b6f885e17325b6c2bb01812d963188b648147013c0514b6b8bee05ba418c39310612da62ba816e96cf144c2d0858696cb15bc0b742bd81c60af25b1c5590ea6173251ac37b14691a660438698813b))))) (q (q (q (ReplayFast.packedGroup 6 0x50c2058409197602d605a8cbc8bcf179c070815c8bcf05740a1813f00ba25e465d84110b773ae465e438987121c0a025c04b09af0dc465a442b8b5e331a025c41d078a012c1ff83e701be08ec6f88949195e084c65843b59c8a148a1a7c14f19810ad620b85e7198509c606b85bb085505b603b8c1480270874108821b198a32bc6418013014e32fa009c2190b72035c0ee82a10a7210645bb8d6f00261b6c38582b508560cf41a984d704ee3bfc1a786210c4605b413840138a7210647708f1f076a004c43646a581ae0a8410d86548d033cf466245e78822102c65e8cbf010233521f8c3f1197107160e281cb0ba7031c659403f807e32a22c4cfa3195115360ce8cac8a870dc4656453f842632ba296c5430a7d023e04781988a4b0d34537451f86a20d3450b4445828205620a3c1470c66122a1f4c4cd07f90f2e1e58d1b07d232fa1e5c3eb07ca32f2068c0d1088a0f2a27ec6dd0fed13ae0cf84750271129620584f50855109e0a184b287970f9421343ad870e0eb21a4c351187d093e19f833311e9060e3108bce82cb0cf419f88d4803f05940c3801e82cb007c0c183cb0c0e00ac2ac81650f8a206c19b885d1c5a092c78782ef17ca37142cb87ff05a618c471a8bc88307007c1e5856b0692060c3d8824f0fc1065e09581968797007c1e5831b0fd90f2e422801f079620b41698e2f0f3e05a441680bd06ba1a441a6898111110f2e18a880a83f307e43ed83370f750d7e31d8b8a832f132c0cb4359823a065a137c08504dd061e18d87e082cb05944284185830e06141af4349803e218c2b38850865b108427e426d8882125c1e4424f80f601fc2c88730846b01ec03f873083f30cd41a087c0830f01ec03f8524830b005c0148cd103f1060e18d801e82cb007c2ae8856803f21a400f802b177637fa062c34d112d01c6304881e80c3164c6ef4037869a1d3200fc183103603140388165003e018401b8869017a0d64040807f00fa1564120834d03de06140b7862b09d616cc0c382351b3a12d428f87c6806f02f40388359018a0594107801f00c215644068349048200dc0f787cd049622f2062c5590f0a031201bc07b00fe00da062c52900e20594107801f00c201ec03f8559107209b440b824f065a31c43e984a506922314125803799da00dc062808100fe36042f38d7e865b17dc300854c849f156400f806102ca01c41368817107214a416e820f017a020403d807f0b2e0cb413081ef06b20a3445d83330692164c46283cb0a5a093c3a843cb810201ec1e58cfc8a5b031401b8cd70d0209ec0f48d5d0bce357a196c81710721f4c19b8597118a092c1968f39168d09b641c82d318e21544630824304821f4c2cb850d054a0774462826d04961624369435f80f601fc3b1407182ca007c03888688537188c5ac40718ab21e142ac8061002e00a4121824119a201c20c2cd430a6234d2038cd2b053602f41af81850b6201c4409830f0fe50a6e29687ee80e3083c040807b00e201fc03e859d1a7e351c6a58cdf1a9e0a6c1a98411018a365a0c2c7e10ab21bf405e855906ba020403f816f0c5218ac2d984eb0a5a08d40c287fb061e367425a88068a5b0c3c40642338c5a059a0b2c01f02ca34ac2ac816f0c5608cc05e84eb004e05241af87a90f5a1ed43d983490f05059600f82330f7105860b081651d11147e413824b113908d611a852f0a5a359a11acd8b0a6235a200fc01f030608d2252c0bd06b108d611a886884cb17dc5224235816e005c1288265017a01ec015801700fa15640b786470c5212c40a78151095e06441b085b3075a12942e982350d4a147c3d0882f0e56203228fc51f0e8e1ffa352c07b00fa0644405879f0d4a20b22e9c0b7002e00a411f85d30b9e07ec2c98438894b191c0a882c58d8605ba132c0b7002e09442ac84a51496306431485f7096202dc00b80290ab21bdc1328593058620d411f426580f6005c03f802904ca0b14145883583f6203e0a8817484cb02dc03d807f04ca08fa37bc5ad101e1bdc43a855b10f11bde04086f71162230c5e088a08def156c45488b70dee2252407c8bf115622f444c86f710ed149e05b8526803f007c0c1c5590dfa21a200fc87b003e060a3fdc32906a21fea00fc0bd06c2007c40788bd106a14c41aa8c90803f007c03f85b3114a2fa46438531101a0d544174c87991e160c64b4be99932160c64f48a58102326c6448c95030a0bfc406487b977621a2252c0bd09ce129427547a38aa61804182418390f62eec03e8c8b00f6321c649873f0f46060c646487b97d2215a1e5c87b07962292649c0bd09ce01f46458081194222925f4c5b3194a14bc6494b9b887e17845f48d30940b07bc61544678b22119a4dacb9b1001261e08f86f492eb181c2b0875a926b375413941e58f3a077411e41e3926a28140f1898683c307944da81e112e936c61fa80dd08750fe61fc85ea8ebb143c3ae4d0b89d614123f4caa10ace2a9a2ccc5991a161fa2123c2a5048d0e46308839084db0cdc13644698d46241200dc01b08d1365e01b8ea49af3113c32fc6330286123223dc62108f6197a06cc64f0515011602280d89aef013c3564c4998920e1c00c468b889e1a2a6bac76d0986127c02ac05502f10cb61aa82cd065934c626581769a2b156c2ce861f1c21343e14f820a985317d461446558832) (q (ReplayFast.packedGroup 6 0x32d201acdff0a5237f423884871952067c01a8cb700de05b463a8cb3011232aa025c003197e32b46fe84871952067c2388dff0a5202cc2078cc71276331400682fb08d900d617f896f1a1d003610b821d195e089c65a40039bfa121c02d800101c2000c663893b0d11000e6568ca9033e13b4105400180c632fc000840d198606f4069400180c632fc037804b195a000464181fd196e06e465481b5195632c417d82310d4e0dc472e8cb5044e32bc0e38213041100060318cbf00de32c400180750002002465581b3036a32a465b8a3f0701000e0318cbf00de012c658819b000633141118b91053e32dc0dc81b5195232ac034867f1d4e08c2001c00d197632c40018cc70a8a1b740318cbf00de012c658819b1725000e0318cbf00de003465d8cb103360a847718f1d1e1a019465c803500060e146fe838b075611c4479842d090632a2037c0d51959012e2948cad001a32ec0318cbf196237fc06486b9070a11c465e83ff00f20f9c0a08ca90df232dc0da81bd1956330c25a8a8e801b32c40068ca9037232dc14f8063197e32b406a804b1906102c076853900de331a076c21f0cc901be0318cbf001a32a465680d5036632ac03a819b196206e465b829f0376330c24785b50a5216c2025c00d1952053c0318cbf001a32a465681bb198613cc660850908e60504556400d80c632fc2058cb1033632b406a800d08ee330c0de81b7196e32ac076829f05fe135a006c063197e32b406a840b001a32dc0da8cab18ea32c41498cb5001a32dc0318cbf195a102c06a8011190632c41138caf04260bec025400d80c632fc656840b01aa0044641800d198232c405d829f001e14c46628df10b4632ba006ccad08ea018c65f840b1962066c06a84f5026a1aa475a8701054e0ae435b83b3076e1c7c252849d0386003419f8ee3052625d2031ccb100de33141108062826b32c427586f70389018e09a8543196a018c6418cb1035e32a40dc8cb70b56089c65741af835e08160988156835f04d42a18cb500c6320c65880bb044e32bc2d581c7196e06e465482fb040a082436d82a10a5232ec66380c90b92129c21e4135995a32c43628e05026a32a41188cab036a0da465b41358372034e0fe8cb6814f0a9411f406f80c6320c6568cb116f62de40538cb50526034c03740a7817608ec2e582c1087a374c6b5406f996201bc66181af04a601d40048cab036606d46548cb7026a0bfc053406f80de06ec654406f836e32ac0de8cb719620bfc03780a79cf2029a0d7c417035e32ea053ccb100c6320c053853484a7018c64180a7195e066c065896d1c0a397413a8253195109d665881b9196e0bdc51c425380c6320c0538caf1962066c09a80ed036a0be465b41359962066c2994063996207f465b81b9036a32a465580631c0a08c2031c063198a07f465b81bd198606d465680cd04ea32ec0d78cab00ea32c40cd868504a632bc09a80ca835f106c2098cc7035e32f209accb105320a4c09a427583fa32dc0da8cab00ea32b406681bd198606e465480ed00c63314658819b082e11dc48c88fb180a381465a82990d0a32cc12980a9195d07f61b48cac835f0e3449d4135996632d4054c2750a95018e03180cd1959018e0548cb10446066c0318cbb0a6235bc14f8cb70dee39cc03440639c1232f403c8cb10446155466180a9033604d4786825300c632e465780051bce14a40fe8871053232d47b08cb2826b01e4658867f1e3a3a9c0d78cb7037206d46548231195502a66588223015215546618417197604d435a45559962066c0dd81bd1952155465b41c585fe32da09ace95016632c409a8529038904d675380a91962066c09a8cb70e62330c0dd8555195104d60dc81b5037a32b465480ed198604d420984711b1a32f2398c4130a5d1cae32785d48e07034c65646f7833606e40da81bd195203b47ba8cc289af01d475741398262054a025ccad01aa016c09c85290a7214c46638cc5009632f437b80df09ad1bde04085230182330c0da8477195601d446986dd85263dc465a4139838e32b40cf805b04121b14702813902660dc423b80ed196a330c03e80df0a451b6e0e3886d14720824663829309ca32d22d1ccad033e168c65f840b01aa32c417cc2f9038e084c14f82050d8a3c7c7028ee3001204ca2d1c2f9195a067c65881c704260a7c10285a30d8a32ac702813908e211dc66181b709d11b0e17c8ca88d13331429fc01f018107160e282068a6b28e4657446d88da04e2297c6b919790fc61f8843a801f06ac17f813b1dc63c5478f800f041904ee004800b027513c60d18cac891f1034247408980be06f44e480c3011232d406f8c83004632c2044c0891f5e32f2044c1bd13920224660847f1bfa00c40634089811205fc46d420b88e20a84278820b0a5e33140538a47195d13c63628e0505f604e2105c2a105f6082a276c20f01c213c429f4049809214fa272c5290a6216c42e38cc4884b016c738440981c632fc65680c3017632e41f38f0d0d120a9c21284ed09e6139466143f78a6a057429a8c83015202cc0a182f30d8632fc2058409197632f425083f71b191b0e29a8c83015202cc0a1813f0bce32ec20b84e91985179e17984a101920fde65c8529007a32c410f83f68a6b053c2f344ff85260a6465a8535196513a627f84e88bcf1b0c2f38cbe8d87) (ReplayFast.packedGroup 6 0x32cc0028529011100160108cbf002632ec0258c83001a32c46f380048043004c65d805f0002008429f86808043004c65d80210a520324016802309e2330a011c48711e100860138cbd198e004c65d800100be00b44e48cb30b0632c40e58021001a0a4c0258c830436000c47c86c10d923bbc53582eb04ae16a42da843b07c60f440b58022805b009c65e8079005a003465882930e06009c65e80790096320c01080131976086c2948de71d1632e2016c021001a32c4149804b1906086c3818b90804f004c65d805f0096320c0068cb1043600044e48cb30d7214a46f088f919723a5401e867f0151008600080131976017c0108cc7082a16ea010c0271986003465882930e06012c641821b005a019465b80131976017c0108522804f004c65d805f0002009a016c0131976017c001800107ee05242438cc3004f104c2dd40138006000401380b1005a004c23883f70291009e6588027197e00ec00682930096320c10d87030cc900ee29c803a802700b402e80130822012465e4013804e32fc0068cb10526012c641821b0e06018c009803b8a621a04663402d801a32c4025802c804f32c40258c83001a086c149840b0e06199429486a50b66331a006ccb10096320c10f8027196632d406888f91d2a19fc0068cbf009602cc6414027996a01bc02f80011391003665a8cb1001a33142e5806f16f22dec0138681198e000402f89c919660a7406882c10396012c641820f046e081c6578e950076034a037c00d198a2dec5bc8cbb00de1a042e58cc71962009c06a82c1041e01f206ac37d06ee0fc465e40278876009c6fa407d88320f7c63e81cb00f901be65f806f196232ec06a842a80df32c465f8cbb001a33140258c830b8e01bc66340d58096320c037c2a1043e012c641806f0ca9034e33f8ea1195903460068cc5196203440698cba81a314a406840d38a5214e47b88cc681a30004065c05f018200ac6ff400d9962003400f80010a622f8465d400d801a214c006805f00ba15641328b81001a32c402e8a431951022618588f8801b007c006404b811232ec0258cc5003e32b4658853101a6030c06f80e1035e32d465f80d10526102c06588ef1add0226044803481a7012c662801f00b60032068c293081614c4138870b1dc23c7c25b404b8a86012c65a40cb995a13d41a74005997200f410d800501a214ba032cca90356162201fc069190500b601f8c82804f10ec262843c804738fc65540218056020400f8cbd198a104449d8cba800700040138021005e000c65d8023195600b420b84110816330c65e8cbf07b610c441d402d805a050403280ed1952034c0738cad033e10b2032c47100ca330c010802700023114060406581da32a40d68003197611dc06980e7028210b4016c02d00ee174a009c5390026018e0e88d570771008e0318cb7004632d40008cb101da000c65d8ca900ca0ad46418cad1d0e0f5a032c063196e00047438023196a1c0c0324023996203b465481a501a6009c0008141084a008c641406581da32a403a81a501ce034c7574063800632ec0768ca90042009c00080630816030465f80e10271018e07681411952069403a80d301ce032c70280f90265000e001806301f232da031c00305e600041b040058b6a16e403140038002000c65f800501aa320a002c00501fa32d2002c003197e009c000839e800700bc6ff85291bfa034c03781031986000c64180fb0d4e381472e868519620194002820c81fb00bc6fe80d301f61a9c7028e5d0d0a03f4658410380de00bc6ff85291bfa11c40768ca901a6039c0d6840d1e2a04ec65840fd84361a3405440fb81da32a40738471026d03e636180ed995a03ec663810301f232ac0ce80fd197600bc2908cb101f232ac03a80d3004e008400080c1018605b4076819b196d03f607d8cc702da009c01080010182030c65880f91956034c29c8419034d03ee07e80fb005e2dec5bc85b30a52152465d813502da009c01080010182030c65880f91956034c20881a78a9a35ba0cdce870cad05b60138cb101fa03ec0178b7b16f206bc662816d07ba32ea0b6c027000232c40cd8cc7002632d4212816c833703ec07e802716f62de465881af198a14b42d885c7043232d20b6c21f190503b6076814101f232ac65880fd01f6009c0168b7b16f2066c29485490a5a32ec66281af0ba6069c069802f02da104409a41af800208741118cb5084a320a0cdc5b301d905060108027000239ba076c021004e00047378cc701f232ac0d38cb101a600bc01680c71966072c19480ed04ae160c09ace631979040e07d80f9005e106c20c8cc31976040c6fe40ed80ea034c7778f670832105465d8e0919790356010802701c20302069ccb1053229b465940b380de14da054c21b126d02260008425002e007c1e98cc480fb32bc0548cb280c716c4663404b800208ec293842480930204006c0010181000e001800d198a00741e980358a8632d2006c003071a0e1465c802b000200341ff83cb084a016c65a822f06ce252465b806d0a45003602d8001001a32a42438978801b0004102847f09d1000e6588dfd090e32a424284711bfe14a4656805b00022dec5bc8003197e012c037800d198a15042a28cc7054231d40078035195632dc024807d0c0a0d82006c04b000632fc6568001003e003401a8293084a))) (q (q (ReplayFast.packedGroup 6 0xf721c7c05b071d0c2e02d830a84eb016c13a422380b6088a291c05b16d902ce02d80b2816b016c05a452180b6251a054c05b0151147602d8d4c8163016c058438980b60e22011c05b0045142e02d86048a13016c61c44ff80b6308a060c05b018100ce02d803289eb016c6e444f18626256a276c31b10b513ae19d887282c7058c4ab44e996962b4a272c33b13c9135e2b38bf28973159c3be837b1a2e38c40ee85db0bba1dd434184b914410cb61b8832c84430e7411085db0bba1d941e044bf9712241225cc1050d2512de3718954896b12c428544a5885e08ba250ca610ace299224ec31b13a90a362c980990519091e33c82470b7d123e1a38c2e891b0c54508448b9462159c51944878636277a242c31b13a5120e06d82c289032aa46058ad288ff0c6c4ee446d8eea12fc5ae43118622272a234c3a30271045e02d8127022d10f6613811d10b510ee095866d0c0606a2218c339035d10b62af88c880bb026402e42b18a3a1aaa07dc12b188e34c205fc33f0c162d7a02dc0bf00b6219418a87fc80b702fc21687fd00b615d4466405b8ffa10b42ac805b10be21342188b470f1a19e42df82a505621ebc2b980fb10a510c62cd8858885b1ff41a8864702de17dc3158843061e1f7436584af09621e5441e884703821b520f2c51503c910ae287855b078110a63048b2c8397072c565442592b62b642af8ad283eb015c0fa441b833a36aa20cca570842299218bc943062e28420f1c4cb02f907860f081e2882b2e9c59b8b4d167d104e0a181568823031c1434409895207fa1ffc3ff181e264c56843ff95be264c2b4895a87fb2cc45a18af287f3311428443f780e601e466d43f192e2233c4b5894507d305a44c043e785560ac44e243e18c12182c57e43df80ee01cc03c8cf087bb37240bb43d785a60c1a1e9c497093625a21e8c983055e24c21e5c62d1c750ee621a85d0876f2bac5988b19092a2c021dacb2909aa2c421d0c1ef02e50e7e0da8480864b136419243939cfa0642148c07705223b8a1c8c07700e633ba1c7c60308a2114c5fb866c871b06dc71f802f1cc50e2e2fb86010a9d0e06201892307f90df63048c6c86c31c84343434f884217021a2c01719450cbe26980de85d71ca419383650f1e0baa0a3c4e1028d0ca6017801d025d0c960b484431e82354a06fc16901bd0c36705839309190c2e0f581f100650be622786be85ef0d347168eff1e1e177c12942eb98aa094a15ccb5313c90ad65958b8d165d0aa621785d483fb07f433842a7950a277214ec5f70bde0a72150c56714c20ce4484429d8bfa180c5f340ff81fe03c214cc4a31bf909d608a8123006505062ad814081c715d407142718c422e0a135c4c917fd07560ea8d2e84d3128c6bc42678c5e348a131c07319a5095e2278d7484ab03741fc42538666314a118caab09aa2ae20d2c1a51e2d08be262850a844706d44e4419b8542066a110c39d093611a210ec9650ad62be210dc4f7097210741e283e8842f110433742138552167c2df420d854a10742e0420b8a1e2fac2ad84bf0ee9081e26a8428840b16441c841fd8da231aa0f2c50f0a2e0e820e8c1690649072e26a83551dfd07162ce813a8387182c34141b9823e05720d9c4ad0cd506be0b48bd483570d9c53941a7859a1ce20d1c6291c2d06862628b72833f18c43d1419d833a2cf42d08b3e833b166c2ce8b3a8337106429c83e082db068c0d0870c82d70d140438934829318243058aa08283143c5928ce3109104ee3bf85bc807f167401f4139899205e2099c0771e4d03f6099898d01fa0c3c4c241378b3a29cc671853c826b0b2c19a82e8826718b470b84011342041425784a9133a267c367834d132103f670c8125133a267c220810501fa040c24989911856235419c86828207304470340fd8c12268a07dc7890e6e079207cc34d1e8903b6265819881cf2a6455340e58b7e1d5458586608023102c00840e3856e173a06fce3301ab1e24372872317f60cba069c38f1bf903464a9898f1295030e2b986fc8173092c5e240b5828618cc6e78309091a17f42f7860107761814035815a8167130c09281a90c0611442298bf7039d02c61698c57174102a63178e35185e050c30183b5091502264aa855b12a501f6519830f13c901be01881be80d3163c6e84065889e11446334063874a247a02fc6070eb501762c9828e809727144dc8421134d00360068cfb19d2098c67a4049960a135458d403f8ab6143c3eb403d89461a5201dc3450d3100d624b8b5c805b17dc3654027867a31ca011c0331b920e8c6984021960e196a009c6010be60c12006c00d1afa09a46ad400d84d6099c6ac400587ea0c3435640038e1e1c544b98ade80030004654804b0271000665880010096000c0068e8d000a00d40718cbf000211c4205871f00260eda006ccb10cfe012c641821f000a030c025803e800732ec241815c800332c4010800d19760014025800100760392000c021196a0a4c0258c830436003465d8003000205241fb800501861992010c00d1976000c000814907ee0bcc00280c30096320c658821f00d219fc74a82550a72004e2728cc6801b000c000814907ee00140258c830942003407284090169003600180010292001406180b90096320c2f384ff196100160098cbb00be012c641800d1962086c38180011392) (ReplayFast.packedGroup 6 0x904154c05302a504c618d82cd0572275c0988493092e0aa44ea41318ab20c6c15c89d70c6a04c429f42a98c6204f400f85590551034e2f680d2859b0c6c05a82cd05720d1c4eb89db09aa12645fc42d7867e2a0a011c11f00450b3600f8559060604fc060852300da090a15cc631035d02d631a8003016a15645fa85af071506be16981ad9dae0c1205ac0b50ace06bc55a4131888e18c409884d90c0206b20d7c1af016a159c31a860709422b04158c44709b210c2154c06518de1afc091852118ce0e1463041af816a18d40d78e2f06360ae20d7ca4f016906b630b863118c2153c1d8859708f21c7447640b58c6a000c0d781ad0c6a0ffc00f84a70169046608c8032835f2b440d78aae8543165c1c541af839618d4303890909420a8455d844709b206ba098c4d9088e0c141848347026211ea09ec2db0279072e717847e835b072c56240158882186429585170a2a11f423c8015035a3ab20e5cad1039638bc31a83ff0ac2072c31a82a909320ac41668aae855318d40018635059a18dc2508aaf13ba0cd426a860705510b36318801f0ab2050c28e811b00d6054a158caf71c3a2c3a154c6750b6d072e4848ad10c6e18d43038ac5159e0a8425081cb0cea2abc3c4848f0d79072e31b863b0c0e135463685b6834f0cfc4bd40d586720d5463484d302d20352075cadd0ef6269203ec03900fa2b2c569860914ce28cc19983550c462d64561407d80fa00e45338333146621a4189895b016603ac56140ff934a076456e40df85ae069a01cc3150072072c1a48a1111d628a41188a2680730c5403e87ff063e24e401c80b3895a02ca01cc1cb11d62844274807d049e0d241ad803914460aa4249863b144e05a406f84cf0a060e9c510839d1c0635040ee80f101fe044c0e742a99446289c22180df09b22e3c2678a250e4a288214dc58f055108de2618236852f127c17c4237893e1412118c339065d072e18a807d0d960b1c1a4860714220c7c49c8a05131a076451741a7898e171447b80691aee01142378506833708c426984d91559055604c84cd032900e60aa8ad31466299c304803912220ce439d8ac28073066c1ff803902aa299c1998ad30c1228cc311886900fa10f41c78e1d18de072c55b419b80fa00e4095815514ce0ccc56980fb02e60e643b9415580fa0c540aa848d033600e41a4812511d6181c51380df09a613443b68a2882ab0c5401c819b09d2122c62681970256132c24981a90d2a0e3c0aa8dc28337093c0d38039046e083414b833513ba278c15c819b0926047c123419b86aa066a14bc2370622069a123c43b013203b211bc3330072069c2508247092608dc52e4247832e04ac26581a9071e0c5a11bc3490fee1d9c585870d18d2136452f864314b5069e1998a1081d70b343118ad3155205240754039807201f20cdca7913c1019e7168b0b00cd04462cd824681d7110c716825b0a222b72033c6bd15b900e61a48039049e044407580390692093c088806709d218e418a83491462066c3c486bd145d066e508837d11d5019e1a48039049e019c088c1491466299c56181a71221019e1278c4c807300e40338493087a0554621831509e1019e1a4835b00720ffc2bf8c590336184c0a48da7094e019c274811102ff13c451941118c2614e418a8061144612e4518406798b214c429b832500c20e9c21b8d991b420ccc20c8a9080730d240a480390a92019c24981110c4605fc5618eff09a610f40678aca82ff124c3f4849b023a033c1fe8567158904462458a2a80cf00e42a484a100ce03ae27483150915019e0a48aa915a628cc56182cd0c46110c15840398692052401c849306ea10f40678c4300ce0a6a067c4c7032639540ab4067862a310a01cc19b06920d6c0a480390a96369a01cc20f02fe066c1a4835b05ba15dc294854d087a34640b98175047208dc6b68445193a364414987070072033c14b8d4500ce03ac088454d83360d240a4854b86ea10f41d084a70a7228cc14dcac305362b2a29cc315144e28a4601898c86eb28142984325866629620cdc349033615fc1ff8539049e0dd41ee83250a870c7c18a8938864b0c945194375833615fc1ff83750a730d241ad85391b4e22cc08e81548a7304742a1419b8336093c1a48538864b2aa45338ac3064a2ada29cc14909a20c545618b51156d13465138b5114490f761ee890086eb093c1a4814906ea38b433a8b0b0ed214e45618bef156d0dd65198a27144a1364386419b86920d6c0a48a050336138c45984b31b4a134418a8b0683371b2c61581f3023a083c263873f0a12064c1ba8e5502a616bc11c838b000603246928dab1ae2367c17d819a8a930ccc2504155898e17140c984611caa05522a1c4b3098e17140c984610a8513465198a2909a22f644c6420d841a2f0a2a2c31913b9150e72a81528a831594566453f981a2b0a268ca2509a2289a299c1250d2513b60928e2a80fb13b403e443b899606a40be84510a65083619a83411321015e265812b0876078c50e8057100504a610687ca804704a401145398c3a18f229bc33314c114d65e389da8a670eac028c051033114be29789e48a630ccc19e89908943128453340658bfe0192297c1e7134906d60da81928a5b132c0d9811f095a141408081928a4f15ac2ae895487bb244424b89028143036c050405b80b6)) (q (ReplayFast.packedGroup 6 0xd240a48070870f02e450282c5072a01f41fe80b9070e03ec1e2803106b606fc1a482cd00e30d6c298826501fa05d40388a971b350ff62b98b2287bb09741d786ab05e2116a016c02d16d10b1605c807d023a0b1403e80b90d9617dc5b485730b610b3630483dc84b30cfc46c4175959a2b446048a2a81fb05245518aa71812288a05cc0b903de01f408180b918e217dc03e8b6902ea16b40f780fd08f505d605c83a103de01f42b98bad02a2090207ec4b1020503562bb8003083502e606a80b900fa12c44bf40b981aa034c07e81750962040c32381dd04b215640b2835b059a147c1ee816504ba0c045668acf14c2268c05c8ad0859b0d240ebcb5707f905d601c8165055a05d20e1ca811672307c59a41a796ae380c54b8aa482eb067450f8e2d16161c6c23741678e12105207ec0fd175a01f207ec0d5096201f206ac16506b6115c03e80d50aea25fc5b4888b092617dc30a81751c0e041412c80fd0a3e0f743be82770e260d940d381c30e8a2c0a07ec1650c120d2416640d588ae01f40b2847d175a122c03e847d175a16b40b2835b0c12097433c834904ca03540ee83fd18322d5a06acc5b0c2605cc70380fd1ac2180c2fb81d702ce03546c385591761122e28f8149159a13bc56743dd8c1630941ee8af888fb01f452685ad08f712a41ad84e30692066c1328da888f3293403e446f807206745a38a5081d728cc55480eb14cd115e09281750bee38ec03e41d98c120762223c50f088b182477a443d81760b0a21dc75f0f3a2cea21acb97038510c659f8b571671071630f81c4850f2f9c14343fd959e2b546708ada852f2a4454f4257893e0a5c1c28256832f1934325801918920ff2031c1970256018a212c4d512a1106656f8a9b08422b2a203c4cb099a0e9a132cb21143108ee11d826487e70fcc21c43ff95662b721fec40705010fde2a3803887e338ac0a68308843f087c6bd40d595920354487413b8b3604ea031c3a300c50e5e300839687c328b42ad8a2a87bb29bc12589a887a7092c4d540d594ca28c406a8ac08763144c2d08b8d08e614ea1cdc7370e9220045ed8586812b047c04a438f8dfe148428543898c360e221c5c2910c790e2624c8e3086fb10846e342918ed60a421bac3c10bc20f320fac39903e90d7e251844f0271044e19981128687275c24b89d4839f18d41ee41b3839e27cc24c89f4812b131c0cc80950dea06cc25683259006078a0fac1dd00b9018e03181748253194c09581f501f50176094805c80c7180c03140df9c5e037a110c60d18ed06e625681b882af126c11040cd82ae1092008c0cd00210b5626384b481c7164407142cf80ea0fda156c60707c109ae228826a853f192c62e416180ea0582148c6090ef90a36319851c801f0a7c007428b851a16342c0425b818e0a32126cb571565034e0928c4718dd018e16a80d300c61422118c3330676273a10ec3b118f507b646086451171073e24d849713f9072e19d88e0834f29bc51e8af9121a26a2024c04909a62a22093c33f067a231a08bc12703e607b408b41279c0e05cc0938508822f142408b817482d7164c2d2403d8946113c264846904ea00f20a2c4ad09490486144828b0bde23dc04e410b86660cf44cb40df8c261b2c08e8c2b0bfa037a01cc6350071041e0228198803f115c00f40b589ea00ea059c14b1b9d02c61e98120807709d4637401f8c66051200ac03b002a08c410e801f016611fa01dc0b1043a08c400a855d003e02cc24340158686072c1a1835f15420dd455784970882213c05886170462087405a82f30c6a181c2ac8909067e0a9c169867313460c9454981a703861aac71687190f12041408581070736073c00a8a6103ba096c47182cf007605ac26f84dd049a0ab414843758686347c23f435f81622b341a1c0b5046202c42ac855d06862ac41af8aa3092e1104485833f171e0c9454a4343816215741a1835f863638bc4ef43438162157455180b50462242c19f84a7094a2a541ce835f15790c962d982da860f0cec4c442dd868629da118c2dd158a0b74530834d06362774717890904622aea182c31b13fd0be61b484f885bb02c42ae8ac714c61574058834d0636277c717890b04622af2166c19b1dfd087605881578a4e15044a9404782ae056c0238de4826324a41a08335125504b634f87888243257c24c896082330ccc4e64113867a2652058c13101620b74717831f12862544465894f069a08c2058c2dd01620b4c3188e29060902c616e82d30c2618c405a801f0162130c09284ad18de1a4c0be84a50bf6114c00d838881a704b408c40b1826202d430b82dd05a6184c17c8631003e0c941668e2f01a6165c1ba864f0c9a131428081750a8e0484089814d03ba02c4183843f068e19745b1831f0f161cdc06883f117a61c2410e4375816a04c40d08507063e0e9c2e185c901a20dd45f6837118790dd6309891a81a70be4318855901a50b3605a82dd05a618c400f8559059a030409f83088673132419c81a902f20e8c13a43398992114427a8275074a05f2197c51b0bfe146413a81a8864b0c442b58317955e125c5504311929a125c4a540d38aa20e2c2a785f901a50be668f82dd826230ea16dc58f16dd095e12b82da80ab01540d442cd943610d4395850482630b3409842db87560be2166c631003e15640a1851d00d6) (ReplayFast.packedGroup 6 0x128c0ad432d865a006400a843b012a013c21ac7f7086a1da2225c04f090a2e2424e4435803210d221dc01500320d0c3fb8769086b1824218c6eb0ce908b60da811f048e053c5c08b1d045910be2fe835d168906d6265811f027e06d4181408f8996047c04744278bfa17bc609441b827e0a74184441580320d0c08f82cd002a2d845f889b503ba0e6411e8b9d03c6053c6e7432d803200541968407809e0a42182c019009e005419481dd090a0c141fc429189d60a42182c8df09ae0c121fcc04f1a250cb600c832d0c6215c41cd83f9095a0e5401d80bd0b5e0d746fe80130aad00ee256839500760d7409f8406882738a428244079702056c1fec06b09fd00ee5a28c2905b200ea1fcc01506860f9e2758c4c8737006400a83e7098612b41fc80bd068a0d741cd43f9865207c40f581dd0032005427a8179073213ac70143e789d60d6619481dd0686344a196c6350aee164419683590b660b6a04bc09702460e9402c435980320d0c166801506b10cb600c801506520774275831b16ae278210bc7eb09361f920fac31b1412280410b89fa805f1d043c4802e82af27ec4fc86e303ea232201ac2cd002a06cc31e877106561d9c585876f0cf21da43888157006a0cb425f89e917a227b2196c15713ce0cb41f341cb8dc6072c689438780320ca40ee8015070e0ca40ee830503960d8c6704387888a380c287831b070d06ce18d81b283b717d42f9817903b60e643a5413b8efa178c22240fb8b361af409d80fb0f110fde2f885e887cf055c1a789e6806b27f44fa803513d50eb61d6878687cb086436c43d38c12079c6eb42db885e2d5416d43d1803634ba1e2c4d517310ee653d8962865300e42a384eb06510eb616f8444865300e42a3832900720054626834300720eb434584cf091e3bf21d6c329007200541628c4c87530cbc2b8855300ca01521cdcc290d7d0ca61fb860700720ca412b831b07590ca601c8015189a124c1cd86030752013a065c015189a124c0278143065238dc30181470196197a1d6c9cb13b2237415889d684af095c134432982861a4420983291c5237fc24443a9828e0e861ae8c2e87372fd402743978a1e0dec1c188230dc50a4614887f6805f2c942398848803f00bc00f42ad8a360ab21cac45108d10bde19982f68303060423242078c42081a0abc15713dd00362bf800c82af28240ab89fa870f27b41ce89f884ab17ac12a83f88703311450d411b94b2125c52d40518236014202fc05f06ce1af21acc4eb1c610d0e18d8534862f130c393430586762392166c61b0c320c12162c63510c105660a184a702b102c618f80b080bf166c02f42b989962ee20a9c15d084e054a156c2d903b5096e22784a30c66050c5ee425982a2041a0f9cde70cbd013e18d8342805b064c0cc804f0059074e1f383d08387186c27e41818032184c0e9417589461a6a0b3c313146504a600c81288257112c70940f5873a1d72067c4f518dd00de19f8914803300dc15c801881372e04037cc65168900de00c817504b60b1400c8d1f030200dc00c867302ca03d412c8175020a059c0f982ad013622cc3be8e2d0e261c5c166806f062d026e2c7809a80df10d40774037803219cc0b280f50b5a067473580370256059c0ee877d1c5a0dec58581c300060e0201bc0190ce60b4c01b8e6b01ea06742d68165000615dc6408d8f101201bc28680ce806f059c0ee80f5033a16b400c867302ca000c2bb8c7f033a1df41bd8359162a00da1c0c43b08610d665438a810f3a2a3218bc915122e1b7c48e40ef95da2bc40778af4859b29c453a86df14fd096612c82c59c5e006212cc01904b2096c0ba425981ea0064339818109020ab40b381dd02ca0964569412b8c1604ac61b42bb81f22c5a12dc62d05a60c240a68e26830304940ba406f80de2cda000c1810ada000212cce01049b0f54384850f167506a64e18be31375042e19f833311fd037e28780de81eb042c3398018819f3434222409b898a026c06782bb01e9026e04d80db01e9042e00c84ed0032347c00c8e2f003200540b381dd02ca06a4085424b8612052c12042359d26004a0f7cd0719c1075e5538497156906a6126831682eb38ac00c41678a8e00620a4c5db0889045e287853c8217059400c80fd802a313207dc41d073503d62d983b881d70cf412c405589861afc02a845e81bf0e742eb877481ab06a434a85f51801033e2178df7075a0e0205ccc3501e901c60b383c280df2a0412589ba80c701ac11e40198172006406f8062805b00b40cc406380c6006405c811d0962033a031c4790b5a00e41ad8a1f01a900b604f80bb1c7d006605c8019022e005c16283590c9e00e411a84cd0b0a00a41d480eb005a29341a48070803302e400c802d00f9006616280b9003211e41a4835b007203545b586ca8033006405c803101fa01bc23c835b069203ec031810a82572bfc1e98a7081f702e407d8349003200c407e806f08f20d6c085c2cd0256042c0ba412b8692006405c803101fa11e42ac8531025607740eb412b985602e207ec1ef04b5006623c8019070a02e407d8031058a0d245028071837e01c200cc0b906b60e1c00c80fd0c2604aa07ec387017203f4365412b880e0e9c09583a10b2903f6301839680e30d6c166843704ca01c42988da31b36361c07e8175152e0f94672899a80e3)))) (q (q (q (ReplayFast.packedGroup 6 0x5431a80ed03ee017c2a381070e7e0ca43a182c10019017e015802d002e00a407681f7002a151c05e81f9189a017c10b40bd81da00b405e807b0572096c015802d002e00a40fb8547002a03ec07e41078f4a0c743dd40fb83f2182407d8c4c81fb1ecc18e87e681f71264414889105621e6a076c02d0032061a069cbab13c1017e18e805f05ce2d5c701845d12c902c64de89b717a226b202fc31d0262013c0f081e7093624b2027c609027500b60168d1f005a051c016803d058a00ac00a805e807b013c01e809d85b22fd2027c25702ad00b60168019009e027418f8310813b00ac01680191c5e0c7c09380fc809f13b4016c04f187602c40168145013a0b3400a834301a50276058802b013a234401680150c1215c45298034816330ec015802d0c6a02c401d857701aa00b425681dd0636278c07d839901d903ee09c8c29068e33844ef40ed80560c6c4f18c1d055e07ba06ac23f048201b416140d38c7a1da4015809d11a231ca058c1cf013b30ec016809d00560054011852d06860b340584023823e09ac318857100ca319c09e851b0045027661d852d068600ac00a809d059a18f43b4873701a6344c371830681a7077400a809d059a18f43b7867901a50276015802d002a027406540d38c6a15dc14840cb823e09ac3188053074a13fc76b8b44805b00ac00a802d01a638bc00c832903ba059406540d3805a013e00a802b009e017e1068c4c805b00ac01684ad0986017c00c8533024a2ff40be405f805a00ac02f8329095a0f4435f80d1985231946e7405f8986047c08381b8805b13b4016805f059a0d0c0158015016308341c5405f868600ac00a805f013b07741068d1280bf00ac1948c3b00bb132c08f85710482096406a4053823e2e740f18dcf029e03b4241823c805b00ac00a805300ba00b461d809d00be08f204ec4cb023e041a02fc4cb023e017a016c01500560174265811f0c6204f4016405d91a20d62029c635005600541668577068618f43b4873700ba014c0ee8c3b0996047c04e806b04b20c94335409d848a017e16482c280a718f43b48737051500ae04e802b0a8e184c0a9801500a6017c034829b044e022a02fc02b002a38ac2a38d1f0c2e02740298019098a02c40ee810500be19ec5f8826d0e8a2afa02fc6350b2618e40eb83ff022203ec3c6836300bd014e00a8153005638ac2a38d1f1c5e02c4029861702b20e9c00c80150926046c18f834d01a208e46cc40cb863e034470140b1813a034c015409d805600647158125002a151c68f80b103ba04140ad4035872a13243188034807f07ac11f4035865e2eca015cc3b006a054c01f82b7047e07c40158185051900ae0a98035013a00ac065409d806a00fc15b8153002a18c411f81dd0486072c14d806d018204fc5c083031c7a106c2f788f709d6027406c8413095a0fe20e5c34308ad00fe01a8631027a054c01f8267185e3a4c18581f4807f10ec01f8095009e005421a403f887600d400a8407007e054c25683950076032e11a8c6681670d74009403f87360c1201acc3b006a00fc0a184a71c6e02cc39f845509c20302059c035007e0c5c27580ca807f30ec0a9803f056e1644040c5b30b9d00fe61d8035007e054c00a8095053900fe61d80350396164c26280b300f6020420284030732107460d803f090d02ce0e58153002a02cc14ec04f0fee1da43b787370cf20a2c0ee82919836121c2ce80a716810a2e60d879d090d02ce05980b583e2025a059c153006a12b41ca84c5016a07ac11f8241054a02cc1cc81ef9836121c1328d09085502ce09c80b302f9072e01a832903ba07ac0f88387095a130c0e5834502f217d43018c1b03de121a0e5c32903ba00d400a8609095a130c27a817907320f0c1bd84eb0ef900d661d81cb006a0a2c127c099099a317c1278690851700d40e58e1d05c5093e2fe85ef00c107d65fa83fd0481072e0e5801507cd072e01a8157058906ce264872682af1a2c74f8c2e806b00d461d405d83960ca201ac153002a093c145803500ba0adc04c84cd036618d462f84b31b260d9c6d3405d849e06cc00a87f708961da201ac28b049e06cc16680150c7a1da43b78679006a02640fa81570d460e643e5805d083a07742e0836d1a2d055e3b786790ed21cdc18d8156806b0c6c01a428b849e06cc00a8290849f073c12782b70829093e1668015068618f43b4876f0e6e1d2433c8b610a221d7c40081dd07320a2c2438c1b0b3212120e7c01506860a4204bc06b012d072e0ee81ca82b3093c718415382a6347c0ac415382b2151c0ee8e2b024a04147178153002a073c0adc61717e219ec0ad41cf8c6a0ffc2888445067e073a0adc15b04db0c7c4b2423986ba02ec09f892e82b71d14136831f12cd05660a98c3a825f164400c81f104722fd40ac8427025d054e0a9832d028f129c0a18c2f1b9e051c1ae4153865a056c1d182b706be18d42268153053a1f8a226c59305120a7614e8bf482a718cc00c8239027a28dc0a943a3865a050c00c835f058a056c00a86350aee2e042fe85ef00c20f9a1afc15b0b260cb4264835f04d21a2c39383a3074a284c2b8844d09fd056e00c815b05c700542428019058a185c25f8e3108b60b8c4ea445b8032115e3758d1282b7056c70e832c82b70cb400c80150652077411c815b09d60b14689415b8286) (ReplayFast.packedGroup 6 0x239c583825d05e219e4016805300de003458388e70c2218240bd81770c9e1934027838f005615641504053813e006400681f100d60164120823d0ab20a0c0ae804f91ce182412e849315ba044449382d7166100b6006809f002e006447380130c220e6400d807103ba00b403585a7075613d414f83850dfe08ec208402d8032090411e8559054a2f8c57289e114d20d3c59f402b960e05ec24984330c42245c16b8b0c804715640ee8b57009e2782010c1dd0ab20082009c013002e00640068023036600ac5b8802d020a23443048e2d16161df433b8b0700ba016c17481350bbe2dd4219402d801a00ac5b88013002e008c0d98b070b1e006446886091c5a2c2c15a88d10c12097c1958e2d1616097404282f104d62c1c264805300ba00b4384839916662efc249808309f20dc4139405d91a21824716802d1616079c02d402b8026003400b802303660064468802b020a0f2c3048003004238b40ee8b0b00ba26e44e289af17a226fa015c00d002e004c01181b3003200ac051c4af01a211aa043cefb010d00ae27188d10c122c1c00185770056097468e839905e22ccc24980a30dc6249416b8b2a8147000c0ee82e700ba262a043c9e103ce02c44e04065800600aa011c01900f6027c051857100ca021c011826b123e075463340a380f6027c00c88d1014604143048e2d16161df433b802d00b6079c059c13514cd028e04f807b003223443048e2d16160974178806f005a016c48f81e7073201c204fc4af1759024e04e8269077609d2047cbe301a606a202fc0030051004e1e580128043182412e82f10dc6013c5064013802e003400c88d10042004c04380290ab2017c34587271bd610e432785cc805300a456c4087822a048c00c807b0ae21484633803103f6008a009c021001a005c00c801300be01fe22784a303e605d202fc8d10c1238b4585825d010a2b2c55b89e5153624444d28f45010e079c1b382728053182412e82f10a5e1b8a009c01911a21844318807b0ae20194583802303ba0f44014864d030200746338c7918ca004a011cb0709c6006446886091c5a2c2c318813d041e0bcc120823f00da0a9406080f1005a016c09f81e707a634846aa84631a65008600b800d0042008c001857702ae10dc024c4e3160e10646dd4023822a048c00c88d10c1201ec2908b07009207740fd803105b2319c5a28559068e008c22240498032017a010c437002e003400c88d10c1201240ee83d1014605d42718b0704ba0bc401080030aee0f0c6dd8d050dc60fac5714021803223443048e2d161609741788020805318240bb80650ab2052401440218c6205d40ee861100de05dc0bd864d030200740358021077e15641218c67087a02ca010c50d0bb6008414c8a408093005c006801911a2182403f800304ba097c015867906560e640ba8b0700ba0122015c60900561d744df407f801a005c00c805f00f7128c054405f91a218247168b0b160e138c21b802d00b6079c20c8d6280b7282c50180f913a1008e2ed8efe802f005c4c380228097047c25782468047005c01181eb03e213d43358493023e25740ee808f1c3a003402580510b220adc62084cb00b60e640068559049a1cd439e8b0b06562c1c701836f0569014621b8577000606742d684191b79012e08f84cb0c2206d421782850331008e5d480171c3a00342718b070046014415b811f048e06d411e835d009501462bb8003033a16b46e040239c3a2c1c271811f099618441168093047a19441418198802f005c0068051004601fc2ac8bb700322c2470e8b0700be01ea03fc559176e2b2a02fc1dd023e09ac2ac8bb71c3a182412e8c731c5a0bc439687171736017c5ce81e300ca124c001858f0435017e0ee801907320754633824c8047014400b8559176e003400c8b091c3a017c583807b00462b2c068811f1c3a19ac48f84930732182412e877905e201fc0f3824c80ff280c1b48b508047387401180ca80f715645db8ac280a3005c2ac8bb7001a0064584811f0c1201440ee825d1c5a0bc45cd800d003201ec2ac8bb71c3a01bc56c850f13ca299c0c1822080f7047c1e88d3080a3005c068811f099619ac698855904b20664028809f01b6091200bc01700bf003403d89a4802f003400b807f00be02da037c60300de373a05bc019041a077408f8733123d01fe0688e1d00fe008c03d80191612047c48f8399005501fe03d8e1d0032032c02e407b92ba017e0da835d185101762718b070aee35940f389e480a70aec545404b829e0c0a024c9b9134e012c4e284fb06e20d3a015c60917561d745064017823e38742658019001a1824015801700a612bc5d2895d175a0e6421f819302be08343048e2d0eba1c5c4d880490975014e584802d936626bc5a8834d133100ae70e80190c1207740158b09160e111470185db0a1e0e645ce802915b100ae00c83d1174900a63018b7d1689005e08f84cb003200343048029092605f41cc801716e22c240154017801a2ea400c8b0918e6005c3ab8a0f14160df44f840299c3a0064006860900522dc45848b0718e61e240168a0b14061de41b48f44805b182400c8b711612097417881e70dc6017456c402b8eba2eac02e8a0c80532ea470e801916122c1c639872d002e283c50583ed13e1005e5d5839900a5003601680b700f6005c03f80290056)) (q (ReplayFast.packedGroup 6 0x2ac2027cab5159200c624a8022800700ac001402f8a1e0eb2016c55b0a1e1894222804303be0b7c3c384490255000e006860915be000c01d8ad88057030c00080130032003400d8c2f17ea17f416385ef005602a40308493155227944888ac308860b72015c3470c1203fc533401b8026003430488b31596008c55b4017802e386400d8013002e006401580c3005a00c4287855b08561cf439b8323009e0144017888480a30cec4fe404f88561cf41918019009e0cec474404f910a0f3c17289d680630064018401b8036005a024c4d505f23d12022c55b158d00ce39a873716161d5c01940238c4213545eb8b5a802f003400b801909c9005e0068017004610a456c402380260034554801300320034304825d0efa0bc4389802316922792011c493015222ca00bc00d15bd000600980190002008c07380c30dd6005c2ad80418c1200ee12e8e2d006b19e4585803383561b82011c0010032008c061802b0062156c21587370eae0db437040318676277a016c33b023100ae00c82308047000400dc0130186386400d802b1c0600cc249802280570064304825d0efa10a41788713005600cc2498aa31692277a015c6090efa1c4c12e82f108520f042f0802b15460f34173802c80570f042f083c71545006e00c860904ba1df4178871315ae232401984930035000600c86eb0026003424083a7086e106430480310056000424983dd155100c62bb80031b5d0006006801309020e9c21b84190c1238b4787800104c2083c1798529005635cc24984b3038e11c40a18c2f0412349c1a386c10d8a09ec70282951cc2069419083af128229c2000c00d0026000401840338ab208cc0014031805600c43198e1700a100c600c86090062039c00b855b041a0a5c12e86790dc20abc4cf899d0416266a018c019041a00c411980648063389c2bb402d91d2281a015c437074e02a45d68021890222cc20c8dac80372a9c5a489e280030034009801b004212cc00086fc8047182412e82f107ba0f542878aa2804310dc1d3820f05e6050c04e8c2f17ea12a40df839f090210646938d731a92118c6c440018ab2004c00d801911a20e9c30484b30c7e15cc01081511e5e053c1818309068e0e7c01180008043004c25985730ab2006c00c88d1004208f40ee80299c06111c00b4021802612cc31f85730ab2006c0104023802e039c3048c06804310f405082a5027a00641ae80f70606053401080e7002e00a433c86e08043006446883a70c1200060008e030eba235a00dc0130032003400d806b02a201b4022814f0586008411f86fd03f6027425940218032156401084a909022c240474021860612cc31f813d0725006e009801b048610f41d086fd0965006e00680130032156400d823d03ba00842b98023002e1b8c17880298c12083412e4023841a380a010c4811612380a00dc559002610f41d084b30ae6004c21e83a1054a0064304801b01ce10c41328a488037083430481a717c6021a00bca95073a2a8a009c013095a006c25280130036003401082b7002e00fc121806b0056033a00bc2b7002e00ac63784530065005e2b884010a5a0adc00c88e7047a07ac0f88017019d008600680130036095c2568019004200ac01486bf00460f441204029895a130c6e7813f1a15008e011852d005100ae12b84ad0986052c2828b27060500a600c85590802239c0144023895a130c31883a88043100400c852d11ce12b42618c6f02fa11441e883ab00d609042ac85710051006e009800d0042006c05a84ad072a13fc19c809d03d61004261803b0b5a06740018577008236d46df824101a231bc015814b03b634a423a8b168037003400980210046100425684c30032182404a80030aee239c01a8123003613d401686be803700c40f5801b182e00aa01ac4ad098618240be802d873200b2011c401095a130c30880190c62051c197809511ce008c03786bf00aa0e6412a8c61013615642fe8e0303ba0a1a019c4ad098631bc0be84510616018c1d540238802006404a88e7098612b419786310c120a94037825d0d7e01541788679073231842ab85590b2e20042df8b3e80430034009802108020064584805e8043008c09181470c6210040828019161212b430880330042052c6e783031c7a1afc0c0839901aa1564047403387020b0a011c0d118dd005e08280168043006412180230479005e00c823d0042090a009c01316e200d402781b3002e006400680328057048c27f824a8027004c0158035009e048c0068049095e18b41ca84ff0359013e01a8013002e014c15b8591009e096c62885b30ba1013e0068b71009d014e00680350796014201ac02b0026024c02c8053056e15c4631803480b3004c0158123022a14840498631002e014c15b8571007e01bc63380c70aa6318c12183850b4e03640bc4053802e00ac049809f001a182400c88e715ba2c1c3798ab68067239c3048b0715b22b747168b0b171900ae009802b006601fc5b88017001a013e3048ab712222b0c1588a6680670adc2c886310ae204f411f8243061601b41358c408057004c006802b04d600cc05180498b5a000c2bb819d190205aa019c6110c6204f4185809700de1484019850b055a106c217402b805601fc00683cb086e000c2bb8048805b1d7456c402b8026005c00c800d0c1218c403d809f027a) (ReplayFast.packedGroup 6 0xacc746822b04920ecc26f80f30361004e00089c7062624cc18a89e506a21bb44ed802d095e12a400989d4805b07fc5bf89df005e16742ad8ce109aa03940ee80a6802b000400a80190a8628cc49c803d145200dc5158609005a00fc0d18a2c807f000425784a91446004e009802e804707fc2048493004600ba01ec001002a00642a1803d1465005600080190a860c4c4ad801512a200f62588781007a191a00ac313003200fc4aa803711fa1e3433c878b07061e2437287370b3a0d44313800112a60054044850f119207740e281170b7e084c4248377008630ac20f80d705ea071c4a188cb02c2094a01fc0190002150c189895b0c52385c00c84af0952252c017860b002500f6314857a806f00045188037061e278a01bc01912b200041898a30806300041ad402f806200bc4eb403180020c3c512402f800200644a68313144900ae304860d13b900a600089c6803f0a4c108837880370d6c1a4808c802b254c4ac893912aa0d44670400390620f6a000c00300022142001c0151a3e000a00ac0031c5e000c00c80010036007c7158105002a0c7c4908b13163e29f41f48a80802b25f400a896b077225f200fc4ed0005006e00f80038006000401b40038006000423f400380022b4c70c800100062dc4153400d8c3e04da001c00d00060004179802b0052006c5948b1111722b8459c83b715f6005430b863d08820ed449f870d0ed22e645a781c30546103c388842302da03a4757401b805200ac00180011166006c00a8aaf158a00bc1e2402980022b440008aaf00022b140158003005215cc5d68493006100a626a8001000600bc0158acd1542125401440318c42000426a802f040e13dc1a3872f033e0dfc10e8524805f1084549402b87960004153400d80020032001c0010006003620082a6800700045688001054e00045578001158a003401e804b01860f8c00080030c4227744278acd154216745e88495088200bc01587890212043c1708030807b000415383cb00022b145578aa1142a00ba006c00108fe0034200803e801b00340008ac4801b000400689dd0c2e268c1a08015127a2a8401e8389155d0036006803f80022b4a01bc54512a500c60f28e24805313dc3688b24801b386400083cb158a00040018aa100262aba001c60b0c1a27da000c0311a3e00c4169809b006238bc01f80030002003402781dd00a238ac0828125008a2e5402980cd090200a402a8bdf006d014e2c884c507ee06ba022c003001a000402785790ac6256c2d6819d1af6087c10c8ca7044e0112028c04f03ba00c4717803f0006184c000800d00a204942d9805300b601a42c7805905a1016e0758029819a00a202cc2bd0afa173202acaff1676037c57240538ac615e40e982bf008900fe0188d1f006238ac0828003001a38bc0928b950c12042c716877d0e2e1c4c01f88b3079101162d6804480a338ac018404f8a8e00c2022c19d1b2900fe48a80ef14e100c6001800d13ca0c640184035869a134c0e8816905d500c6001800d0002256a001c4010c5a000c0188e171c5604142768e2f0c5a124c254814d07ae0d1c01a8907017e2ab201ac60915d2244c577833f16a100c63168e17000638ac08284a9092613b47178609006200bc481819b05ad00c63048ae705ae2402017c6cf06d21b5a009c495005d000e70c83cb0002000c0188035002600fc18c89d6807f1824017403580620c644ea4031800200c401a8495129900d6304802f129900c6000894a805f008c1b186f0805b15a430f859d072e1d642df822507c9007e3168e1705a618b41f84013863223a2001c9510632276a000c0030002100400f4001803e3864000801f16e200340098863005a212c0188840805b0f2c00fc001001a21a2009c0c310d10006006801900021004272802f00a20adc2c8802d00261564040401380a200b401780010802004c006803f003e120401a401f894e007c04e82b70b220a6c063812f051100d6000800d002600b40228401003200d201fc00d00260004017802d00a201142008591003218244f28a6715b22adc0c1834d0596143c07a84411536389416d87890ea500d6304875d009e2832016c02f000201442c882b70ae200d4016803f018e01b4060813f17020c0c71e812080a300340008401028e18245338ab715be0d343108066809f1824701877d05ce0dec3898374808b100455440358ae20a6c291813f060606f40d0402f8002100400c800d13ca0034000840114ce00340008401134a0d3456e82cb03b100863bf8bcc803710dc1d384b3004100060068019003600045b884e4805704b4138401b8002006c0158b71002600640068609006a164415b89e5159600bc240824f1222043413b834b06ae062c041828f03ba02ca017c00d00022dc400d802f15b2187c015850f003200344f2860904ba0bc41ea82df0f0e110c561403580022dc400d802f00560064006860915b2143c4f289a50c3e079c13b8357016618245c2402f828615c4146826700d60aa40fa402d8ae2090a015c013001a00045b88aa8803700045b8801a80030004001c0190dd500060018e190001005e0f38444800300ac00b800100260064027802d006201145638aad13b61104312802e80631824018825d1c5a156c01a402d87c62a8c54e883f005a2752027c609009e004c55340318062))) (q (q (ReplayFast.packedGroup 6 0xc03c835b00121efc3fc833d06a2313c03c8077105621fc4194009800a0d6c03c834d189e01d403b869d06ca0ccc13b400580020014267807500f201dc0048019009e1a7461886e90bba188c19384c1100900260008005099e000c03a8077041a00243ec80510fa900260018005099e0004007807500e601dc187831900121fe43d3833118621b9c30a808516d20084408400f80ea01dc02987be8017385442a400580ee002c002800f00020d6c3fc83511b09003e002807700160d340188d84800b000c03a8077000a215400787bf0d3a1b9c18080111c2a1f42008c07900ee1a3c3e7400f800a2154007807900e601dc0088e15106e00843698b0b05de2ebc4194011801e01d403b833706621b9c1808011008e22b2008c00b000a2154007807300ee000470a835b19da1ac46a884f31b05001670c8004801f0d440008009869a1fe2002c003000a003c03a807709aa187c4518820800b002c00280250062196403b8d51184a00446c184f30011009603980770cb21ddc676400b800639aa002c0031cd60012004c0030015001603a80771a7a0024002400b80ea01dc0898a5f0cfa1a72002c07700ea34fc00288ad0cb2166c2d08d37115e21545b2835a800b01d403b8263000600140058d3a801301d403b8d3d00060022008c3f501ba10e2007c07500e601dc52f87c911461a7430f86e710aa021470a8021115d00262cb826300ea01dc0028d3b0012002e2798d2c801301d403c807714be22b434e87610b15000e0128003059e01cc03c807719e2002467e8e450445002603c800300e60094004804d1a0500260128003059e01e4039877719fa0024238807900e60b3c72a8ccd0b660294057807900e614a40074009804a01cc03c8003059e1ddc67e8e55199a0044680803308ee33fc064807300f2002c00480ab015a14a467582ff02e1003e0078cea809b00440264003802200947d7805904c601cc03b8b870eee33b40018ba30b5d000e03b807304c639546658cf3170e382c001839108ee00ca02cc02504c61ddc01280590023009403a80731bf6139c05d81b703760b3c0aa8191032a333c6648e0b19b2138c238830d02a20fcc642801119b90166039807719ee33cc32c8cec809b19646804033869a2082012c033009a0094102805700aa0164412887d0666182c716405980ea01e4343872906ca01dc34e881880af01d403c8077111e297c01586970d3900ce04c8261014a02ac056807500f201dc02c805710de223c52f869d00661ba42ec866280af01d403c807300ee0154382864900ad016602c88ae80af207402b886a80b301d403c8077106e227c02bc3610d39015603a80771e1e015434e882480ab1c5c03a80790d0d000e72a8e0b0c1e18ac2488002809b06340c7860f00ae194414281730099012e307807500f201dc263805500ae308402c828504fe016c69c818d00ae012a02dc057098e119c6d882d480b3183c02b806100b20a041ef40598962131c282807300f23ebc1678057184209f413c8cf900b233f403c807306d6339a02cc60f02023b143168286809705cc0254057804a312c06380251caa01e403b8bb5185a0f641c68c3280ab01e4039807700aa00947a58b87185a399c1c687f080ab308402c8055096217141fd822e80ab12c4025801900ae015202cc11d0095015603980770f86001c41f833d055609bc35940538f7a01463118c30809f1fe418987aa8097013461040478c8a229a021c001102901060008792802f0d0400b403d8ab600da00bc50f002d008619e8668802b187c1d84007802a001c4998943066a010c017860d084a031200ac043007a005420082d50962008436684b10802131c0ca84610171008602186fb008d001e006804b007a250c0108d11009e0d6c0034021866600ec025894900420774020894a809f08140944007800e2e7a025c015008a00f2010c03d002a00fc01b8021008b07245d140219292255c00a803f006e151c010816316ce38544aa403f8b6a003201ec03d000224e201ec045119600fc4a8803d002a10940fe830f0926040c4994045805e010e70c8014807f00542008939007e0c3c499403f802a12c4081803d800224e400688cb067e077401d80210c12188c01f803d0b1e2524020ca3512ad00fe00a88cb067e252c10a802f16a2253a01ec609067e1d3433a877d0b2e1bbc1bd803f007a0dcc2e7403f802a15642b784b6807b00540e086ed12a100ee01e803b13b900f60008a2b00320c4c4a9403b80020c3c5154033866609dc1b282f704a61a7426d85e5039a2ef4099402d979616f200ac01512b500ae0008a3b061e0c4c4fa801912c1008e0008a3280430d4449c401d8002059a00ac0010a85001e00680390be2001c2ac816f02fd001e00e801500fa022c2b78021145e28b42d08229000d008600e8015012200841aa835b0119008650889430402298a00ac46104a2038472381968027000403e400d806e00540068001061e28ac000800d061e008400986ed14520cec3068023145a0f8402040218002309a009c00d0ab21834000833b061e0c6449c8573007628b2006c0010fbe271c1898315126627941a8862313ba00ac00985590ae6277c2ce88fd0a1e33840e28033119200843c5878d0f22003402183830cf20bd417d81c7040607a442485bf077a1aec1bb840b06e2) (ReplayFast.packedGroup 4 0x4c5b8830f0c3e196c01086ed1451008600984d5111600ba002c019130a009c39687570f12008401b803d0009008600c801312fe38642588493005e01244ed401f807a005a00ec50f0b3a187c00e81410a761034016401d8816105c68a401b802600fc70a8036802b006400740118c3e16742ad850f05e20bf43ce801f0a79003e004800680170c3c4ef4003800625b2004c31300120c7c01140098002003c0058a230022003402288eb0c26002400a8069145200d45084015800217c42fe801b101e385a008c00f0002002c0068a210076288c70a839d1c3228b4216802f0abe143c39a846d16160bb400a8a2e801f0c64014400b8d8e38ea004c3130002289a001c0010072000a002c59d1799000e0018005001200ac447886700ea297c1a68981042a221a004c45900ad0016004807500f201dc002874f064e003c005833f07dd002e03c807714aa224a002c867000a002c007c07500f2226c32086a1097a220c44684cf046d002e03a807900ee1a3c322866703da224c42a86410c5215bc2558880800b219c03c8077064e00143478667001607b2002c8b5067e182412f40038006003c3cc80050081003e0c480550d5d00263cb80038006010c001830f0fea006400e87b68007012c001400586a201d403c868712ee31a2001c001000a)) (q (ReplayFast.packedGroup 2 0x140008a2c800b002c001c00d002600ec304861f00060024003801901c62dc42cb83490dd61d32001c00f0076005c0028019041a1824009867504ba1d5c3c4830f131a2dc401b803d003a16742df8a7304260acc00883531cba000a00bc03b000a004c0138017003e1e242ac830f16e200842d08a2e8043) (ReplayFast.packedGroup 0 0xa801b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28047 : (runProg 6 (evenMask 217) (s28047,get4 s28047 0) p28047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h36 h46 h54 h63 h64 h76 h80 h83 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28047 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,Z5387,Z926,Z926⟩,⟨Z1973,Z6368,Z1973,Z1973⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4567 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5575 u93 93) u114 114),Z1114,Z1114⟩,⟨Z2222,Z6712,Z2222,Z2222⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R Z4992 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,Z5786,Z1359,Z1359⟩,⟨Z2491,Z7024,Z2491,Z2491⟩,Z3651⟩,⟨⟨Z653,(R Z5188 u117 117),Z653,Z653⟩,⟨(R u1 Z1677 1),(R Z6044 u80 80),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2731,Z7654,Z2731,Z2731⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4387 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z979 28),(R (R Z5443 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2044,(R Z6448 u83 83),Z2044,Z2044⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z297,(R Z4640 u109 109),Z297,Z297⟩,⟨(R u7 Z1148 7),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2271,Z6863,Z2271,Z2271⟩,Z3422⟩,⟨⟨(R u76 Z480 76),(R Z5045 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5828 u109 109) u117 117),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2581 u54 54),Z7212,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3733⟩,⟨⟨(R u7 Z713 7),(R (R Z5251 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z6124,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2836 63),Z7789,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4476 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1020 u83 83) u92 92),(R Z5477 u117 117),(R (R Z1020 u83 83) u92 92),(R (R Z1020 u83 83) u92 92)⟩,⟨(R u57 Z2086 57),Z6512,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4711 u117 117),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1231 u87 87),(R (R (R Z5684 u36 36) u100 100) u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2321 u61 61),Z6897,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨(R u76 Z526 76),(R Z5098 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1518 62),Z5878,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2642,Z7362,Z2642,Z2642⟩,Z3786⟩,⟨⟨(R u32 Z774 32),(R Z5307 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6224,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7852,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4503 u36 36) u100 100),Z141,Z141⟩,⟨Z1076,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z1076,Z1076⟩,⟨(R Z2159 u46 46),Z6628,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4947,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1291 28),(R Z5740 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2434,(R Z6934 u80 80),Z2434,Z2434⟩,Z3585⟩,⟨⟨Z602,Z5150,Z602,Z602⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5980 u83 83),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2671,Z7538,Z2671,Z2671⟩,Z3835⟩,⟨⟨Z875,(R (R (R Z5359 u36 36) u100 100) u117 117),Z875,Z875⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6292,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R u57 Z2945 57),(R (R Z4268 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4344,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z941 u3 3),Z5400,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1981 7),Z6392,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z268,(R Z4600 u114 114),Z268,Z268⟩,⟨(R Z1124 u94 94),(R (R Z5581 u93 93) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2237,Z6758,Z2237,Z2237⟩,Z3359⟩,⟨⟨Z450,(R (R (R Z4996 u36 36) u100 100) u114 114),Z450,Z450⟩,⟨(R (R Z1391 u83 83) u92 92),Z5797,(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7055 u83 83),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3689⟩,⟨⟨(R Z676 u46 46),Z5203,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7662,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4396 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z984 28),(R (R Z5447 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2054,Z6464,Z2054,Z2054⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z306 7),(R Z4652 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u32 Z1191 32),(R (R Z5670 u36 36) u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u76 Z2278 76),Z6884,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3430⟩,⟨⟨Z484,Z5057,Z484,Z484⟩,⟨Z1461,(R Z5840 u114 114),Z1461,Z1461⟩,⟨Z2613,Z7292,Z2613,Z2613⟩,Z3741⟩,⟨⟨(R u7 Z720 7),(R Z5271 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6152,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2848,Z7795,Z2848,Z2848⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4487 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5492,Z1025,Z1025⟩,⟨(R u57 Z2097 57),Z6532,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4907 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5690 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),Z6901,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3506⟩,⟨⟨Z545,(R (R Z5127 u36 36) u100 100),Z545,Z545⟩,⟨(R u32 Z1554 32),Z5906,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2651,Z7372,Z2651,Z2651⟩,Z3803⟩,⟨⟨(R u1 Z817 1),(R Z5323 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z6240,Z1877,Z1877⟩,Z2914,Z4227⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R (R Z4508 u36 36) u100 100),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨Z1082,(R (R Z5534 u93 93) u109 109),Z1082,Z1082⟩,⟨Z2185,Z6648,Z2185,Z2185⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R Z4952 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5754,Z1313,Z1313⟩,⟨(R (R Z2452 u103 103) u127 127),Z6957,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3595⟩,⟨⟨Z609,Z5158,Z609,Z609⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6004,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2679,(R Z7577 u83 83),Z2679,Z2679⟩,Z3859⟩,⟨⟨Z885,Z5364,Z885,Z885⟩,⟨Z1931,(R Z6308 u80 80),Z1931,Z1931⟩,(R u121 Z2949 121),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4359,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R (R Z5419 u36 36) u93 93) u100 100),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z6408 u83 83),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z288,(R Z4624 u109 109),Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z5656 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z6809 u83 83),Z2241,Z2241⟩,Z3376⟩,⟨⟨(R Z461 u12 12),(R (R Z5000 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1398 28),(R Z5804 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2512 57),(R Z7070 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),Z6080,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z7701,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4406 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5451 u36 36) u100 100),Z989,Z989⟩,⟨Z2071,Z6480,Z2071,Z2071⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),Z4664,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u32 Z1200 32),(R (R Z5675 u36 36) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u76 Z2287 76),(R Z6888 u83 83),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3458⟩,⟨⟨Z493,Z5071,Z493,Z493⟩,⟨(R Z1471 u61 61),Z5850,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2623,(R Z7299 u80 80),Z2623,Z2623⟩,Z3762⟩,⟨⟨Z728,(R Z5287 u109 109),Z728,Z728⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7821,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4144 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5501,Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2402,(R Z6919 u83 83),Z2402,Z2402⟩,Z3522⟩,⟨⟨(R u76 Z587 76),(R (R Z5131 u36 36) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5930,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2662 u83 83),(R Z7425 u80 80),(R Z2662 u83 83),(R Z2662 u83 83)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R Z5338 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6257,Z1893,Z1893⟩,(R Z2928 u128 128),Z4243⟩⟩,⟨⟨⟨Z194,Z4528,Z194,Z194⟩,⟨(R Z1101 u54 54),(R Z5549 u93 93),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2189,Z6668,Z2189,Z2189⟩,Z3326⟩,⟨⟨(R u1 Z404 1),Z4961,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5766 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2461,Z6976,Z2461,Z2461⟩,Z3620⟩,⟨⟨Z621,(R (R Z5166 u109 109) u114 114),Z621,Z621⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6020,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2699,(R Z7603 u83 83),Z2699,Z2699⟩,Z3863⟩,⟨⟨Z902,Z5371,Z902,Z902⟩,⟨Z1951,(R Z6328 u80 80),Z1951,Z1951⟩,(R u121 Z2954 121),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4375 u36 36) u93 93) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R Z5426 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1996 7),(R Z6428 u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z293,(R Z4632 u109 109),Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5660 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6820,Z2248,Z2248⟩,Z3386⟩,⟨⟨Z476,(R Z5031 u109 109),Z476,Z476⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5814,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u121 Z2547 121),Z7141,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5233 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1712,Z6104,Z1712,Z1712⟩,⟨Z2826,Z7774,Z2826,Z2826⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4416 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1012,(R Z5460 u117 117),Z1012,Z1012⟩,⟨(R (R Z2078 u100 100) u103 103),Z6492,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z319 71),(R Z4683 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5090 u36 36) u100 100),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u62 Z1510 62),(R Z5860 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2632,Z7337,Z2632,Z2632⟩,Z3778⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u3 3),Z6200,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2888,Z7842,Z2888,Z2888⟩,Z4184⟩⟩,⟨⟨⟨Z87,(R (R (R Z4498 u36 36) u100 100) u117 117),Z87,Z87⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5522 u36 36) u93 93) u100 100),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z361 71),Z4935,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5700 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2413 63),Z6925,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3545⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5135 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),Z5964,(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2666,Z7510,Z2666,Z2666⟩,Z3828⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z6272,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,(R u57 Z2936 57),(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4544,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z5561 u93 93) u109 109),Z1106,Z1106⟩,⟨Z2210,Z6688,Z2210,Z2210⟩,Z3335⟩,⟨⟨(R u65 Z424 65),(R (R Z4971 u93 93) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),(R (R Z5775 u114 114) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6986,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5178 u114 114),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2714 u114 114),(R Z7622 u83 83),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3874⟩,⟨⟨(R Z914 u114 114),Z5377,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1963,(R Z6348 u80 80),Z1963,Z1963⟩,(R u121 Z2958 121),(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5388,Z935,Z935⟩,⟨Z1974,Z6376,Z1974,Z1974⟩,(R u121 Z2963 121)⟩,⟨⟨Z247,(R Z4575 u117 117),Z247,Z247⟩,⟨Z1118,(R (R Z5577 u93 93) u117 117),Z1118,Z1118⟩,⟨Z2224,Z6713,Z2224,Z2224⟩,Z3353⟩,⟨⟨Z436,(R (R Z4993 u36 36) u100 100),Z436,Z436⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5790 u109 109) u114 114),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2501 u128 128),Z7026,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3663⟩,⟨⟨Z654,Z5190,Z654,Z654⟩,⟨(R u1 Z1678 1),Z6048,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2735,Z7655,Z2735,Z2735⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4390 u93 93) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R (R Z5444 u36 36) u100 100),Z980,Z980⟩,⟨Z2045,Z6452,Z2045,Z2045⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z298,(R Z4643 u109 109),Z298,Z298⟩,⟨(R u7 Z1149 7),(R (R Z5667 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2272 76),Z6866,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3425⟩,⟨⟨(R u76 Z481 76),(R Z5047 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1450,(R Z5829 u109 109),Z1450,Z1450⟩,⟨(R Z2582 u54 54),Z7262,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z6128,Z1743,Z1743⟩,⟨Z2837,Z7790,Z2837,Z2837⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4478 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u83 83) u92 92),(R Z5481 u109 109),(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨(R u57 Z2089 57),Z6516,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z334,(R Z4712 u117 117),Z334,Z334⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u126 Z2386 126),Z6898,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5103 u36 36) u93 93) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1519 62),Z5886,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2644,Z7363,Z2644,Z2644⟩,Z3787⟩,⟨⟨(R Z780 u12 12),(R Z5308 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1817 u103 103),Z6228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2907,(R (R Z4207 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4504 u36 36) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1077,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1077,Z1077⟩,⟨(R Z2161 u46 46),Z6632,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3317⟩,⟨⟨(R u71 Z370 71),(R Z4948 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1299 28),Z5745,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6937 u80 80),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3589⟩,⟨⟨Z603,(R Z5151 u114 114),Z603,Z603⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5984,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2673,Z7558,Z2673,Z2673⟩,Z3837⟩,⟨⟨Z877,(R (R Z5360 u36 36) u100 100),Z877,Z877⟩,⟨Z1924,(R Z6296 u80 80),Z1924,Z1924⟩,(R u57 Z2946 57),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4348 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u3 3),Z5401,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1984 7),Z6396,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z269,Z4603,Z269,Z269⟩,⟨(R Z1126 u94 94),(R (R Z5582 u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,Z6772,Z2238,Z2238⟩,Z3372⟩,⟨⟨Z458,(R (R Z4997 u36 36) u100 100),Z458,Z458⟩,⟨(R (R Z1392 u83 83) u92 92),Z5799,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7056,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3691⟩,⟨⟨(R Z678 u46 46),Z5206,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1695 65),Z6065,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7672,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4399 u93 93) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R (R Z5448 u36 36) u100 100) u114 114),Z986,Z986⟩,⟨(R Z2055 u36 36),Z6468,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z308 7),Z4656,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u32 Z1193 32),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2280,Z6885,Z2280,Z2280⟩,Z3443⟩,⟨⟨Z485,(R Z5059 u93 93),Z485,Z485⟩,⟨Z1464,Z5845,Z1464,Z1464⟩,⟨Z2616,(R (R Z7294 u80 80) u83 83),Z2616,Z2616⟩,Z3756⟩,⟨⟨(R u7 Z722 7),Z5275,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6168,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7796,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4135 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4488 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5495 u114 114) u117 117),Z1032,Z1032⟩,⟨(R u57 Z2099 57),Z6572,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4909 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5691 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),Z6905,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩,⟨⟨(R u76 Z574 76),(R (R Z5128 u36 36) u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 Z1555 32),Z5910,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2656,Z7382,Z2656,Z2656⟩,Z3805⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z6244 u83 83),Z1879,Z1879⟩,Z2923,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4523 u109 109),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1088,(R Z5537 u93 93),Z1088,Z1088⟩,⟨Z2186,Z6652,Z2186,Z2186⟩,Z3322⟩,⟨⟨(R u1 Z392 1),(R (R Z4954 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5758,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6965 u83 83),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3596⟩,⟨⟨Z615,(R Z5159 u114 114),Z615,Z615⟩,⟨(R u32 Z1614 32),Z6008,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2681,(R Z7597 u83 83),Z2681,Z2681⟩,Z3860⟩,⟨⟨Z891,Z5366,Z891,Z891⟩,⟨Z1937,(R Z6316 u80 80),Z1937,Z1937⟩,(R u121 Z2950 121),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4360,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R Z5420 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1992 7),(R Z6416 u83 83),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z289,(R (R Z4627 u109 109) u114 114),Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6811 u83 83),Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u76 Z469 76),Z5014,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5805 u114 114),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u57 Z2518 57),(R Z7073 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5227 u93 93) u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z6084,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2818 126),Z7728,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4407 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z990 28),(R (R Z5452 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2072,Z6484,Z2072,Z2072⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),Z4667,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u32 Z1202 32),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2289 u100 100),Z6889,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3467⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5076 u36 36) u100 100),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5854 u114 114),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2626,Z7317,Z2626,Z2626⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5290 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z6184 u83 83),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z7822,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4494 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5503 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6584,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 Z342 7),(R Z4923 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2404 63),Z6920,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3527⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R Z5132 u36 36) u100 100) u114 114),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5942,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2663 u83 83),(R Z7492 u83 83),(R Z2663 u83 83),(R Z2663 u83 83)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R (R Z5352 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,(R Z2929 u128 128),Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u54 54),(R (R Z5551 u93 93) u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2194,Z6672,Z2194,Z2194⟩,Z3328⟩,⟨⟨(R u1 Z405 1),(R Z4962 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,Z5771,Z1341,Z1341⟩,⟨Z2463,Z6979,Z2463,Z2463⟩,Z3632⟩,⟨⟨Z623,(R (R Z5168 u109 109) u117 117),Z623,Z623⟩,⟨(R (R u32 Z1630 32) u64 64),Z6024,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2701,(R Z7607 u83 83),Z2701,Z2701⟩,Z3866⟩,⟨⟨Z904,Z5373,Z904,Z904⟩,⟨Z1952,(R Z6332 u80 80),Z1952,Z1952⟩,(R u121 Z2955 121),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R Z5427 u93 93) u117 117),Z976,Z976⟩,⟨(R u7 Z1997 7),(R Z6432 u83 83),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z294,(R (R Z4635 u109 109) u117 117),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5661 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6850,Z2254,Z2254⟩,Z3388⟩,⟨⟨(R u76 Z477 76),(R (R Z5032 u109 109) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5818 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u121 Z2548 121),Z7158,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩,⟨⟨Z705,(R (R Z5247 u36 36) u100 100),Z705,Z705⟩,⟨Z1717,Z6108,Z1717,Z1717⟩,⟨(R u63 Z2827 63),Z7775,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4471 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1015,Z5466,Z1015,Z1015⟩,⟨(R (R Z2079 u100 100) u103 103),Z6500,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z320 71),(R Z4688 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1227,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z1227,Z1227⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3488⟩,⟨⟨(R Z519 u3 3),Z5091,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5864 u117 117),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2634,Z7338,Z2634,Z2634⟩,Z3780⟩,⟨⟨(R u71 Z749 71),(R Z5301 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z6208,Z1805,Z1805⟩,⟨Z2897,Z7846,Z2897,Z2897⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4499 u36 36) u100 100) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5523 u36 36) u93 93) u100 100),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2145,Z6600,Z2145,Z2145⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4938 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2415 63),Z6926,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3547⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5136 u36 36) u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),Z5968,(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2667,Z7520,Z2667,Z2667⟩,Z3829⟩,⟨⟨(R Z859 u83 83),(R (R Z5356 u36 36) u100 100),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6276,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u57 Z2939 57),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4548,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1108,Z1108⟩,⟨Z2212,Z6704,Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R (R Z4975 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),(R Z5776 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6990,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5180 u114 114),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1668 1),Z6032,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z7632 u83 83),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3875⟩,⟨⟨(R Z915 u114 114),Z5379,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1966,(R Z6352 u83 83),Z1966,Z1966⟩,(R u121 Z2959 121),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4339 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u3 3),(R Z5397 u114 114),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1975,Z6380,Z1975,Z1975⟩,(R u121 Z2964 121)⟩,⟨⟨Z259,Z4584,Z259,Z259⟩,⟨Z1121,(R Z5578 u93 93),Z1121,Z1121⟩,⟨Z2226,Z6715,Z2226,Z2226⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z4994 u36 36) u100 100) u109 109),Z440,Z440⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5791 u109 109),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7034,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3671⟩,⟨⟨Z657,(R (R Z5196 u36 36) u100 100),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z6052 u83 83),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2738,Z7657,Z2738,Z2738⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4391 u93 93) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R (R Z5445 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2052 u36 36),Z6457,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z302 7),(R Z4644 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1182,Z1182⟩,⟨Z2274,Z6868,Z2274,Z2274⟩,Z3427⟩,⟨⟨(R u76 Z482 76),Z5049,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1455,(R (R Z5832 u109 109) u117 117),Z1455,Z1455⟩,⟨(R Z2585 u54 54),Z7263,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3738⟩,⟨⟨(R u7 Z716 7),(R (R Z5256 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6133,Z1756,Z1756⟩,⟨(R u63 Z2839 63),Z7791,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1022 u92 92),(R Z5483 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2093 57),Z6524,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z335 7),(R Z4716 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5687 u36 36) u100 100) u114 114),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u126 Z2388 126),Z6899,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩,⟨⟨Z535,(R (R Z5109 u93 93) u114 114),Z535,Z535⟩,⟨(R u62 Z1520 62),Z5890,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2645,Z7366,Z2645,Z2645⟩,Z3789⟩,⟨⟨Z811,Z5310,Z811,Z811⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,Z2910,(R (R Z4208 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z4506 u36 36) u100 100),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1078,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1078,Z1078⟩,⟨(R Z2162 u46 46),Z6636,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3318⟩,⟨⟨(R Z386 u80 80),Z4949,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1300 28),(R Z5748 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z6938 u80 80),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3591⟩,⟨⟨Z605,(R Z5153 u117 117),Z605,Z605⟩,⟨(R u32 Z1608 32),Z5988,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2675,Z7564,Z2675,Z2675⟩,Z3854⟩,⟨⟨Z879,(R (R Z5361 u36 36) u100 100),Z879,Z879⟩,⟨Z1925,(R (R Z6300 u80 80) u83 83),Z1925,Z1925⟩,(R u57 Z2947 57),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4352,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u3 3),Z5410,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1986 7),Z6400,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z270,(R Z4607 u117 117),Z270,Z270⟩,⟨(R Z1127 u94 94),(R Z5584 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,(R Z6786 u80 80),Z2239,Z2239⟩,Z3373⟩,⟨⟨Z459,(R (R (R Z4998 u36 36) u100 100) u117 117),Z459,Z459⟩,⟨(R Z1393 u83 83),Z5800,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2507,Z7059,Z2507,Z2507⟩,Z3696⟩,⟨⟨Z683,(R (R Z5210 u36 36) u100 100),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6068,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7674,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4400 u93 93) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),(R (R Z5449 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2056 u36 36),Z6472,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z309 7),(R Z4659 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u32 Z1196 32),(R (R Z5673 u36 36) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u76 Z2281 76),(R Z6886 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3445⟩,⟨⟨Z486,Z5063,Z486,Z486⟩,⟨(R Z1469 u61 61),(R Z5847 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2619,(R Z7295 u80 80),Z2619,Z2619⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R Z5281 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6172,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7808,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z5499 u117 117),Z1038,Z1038⟩,⟨(R u57 Z2102 57),Z6576,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z339 7),Z4914,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2394 126),Z6911,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩,⟨⟨(R u76 Z576 76),(R (R Z5129 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5918,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2660,Z7384,Z2660,Z2660⟩,Z3806⟩,⟨⟨(R u1 Z828 1),(R Z5330 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,(R Z2925 u128 128),Z4236⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4524 u109 109),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1098 u54 54),(R (R Z5538 u93 93) u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2187,Z6656,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u1 Z398 1),Z4955,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5759,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2454,Z6973,Z2454,Z2454⟩,Z3613⟩,⟨⟨Z618,(R Z5161 u117 117),Z618,Z618⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6012,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2684,(R Z7601 u83 83),Z2684,Z2684⟩,Z3861⟩,⟨⟨Z892,Z5368,Z892,Z892⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6320 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2951 121),(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4363,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z973,(R (R Z5423 u93 93) u109 109),Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z6420 u83 83),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨Z290,(R (R Z4628 u109 109) u114 114),Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,(R Z6812 u83 83),Z2243,Z2243⟩,Z3384⟩,⟨⟨(R u76 Z470 76),Z5019,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5809,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2521 57),(R Z7074 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3713⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5228 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z6092,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7732,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R (R Z4074 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),Z35,Z35⟩,⟨Z1008,(R Z5456 u109 109),Z1008,Z1008⟩,⟨Z2076,Z6488,Z2076,Z2076⟩,Z3071⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4679 u114 114) u117 117),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1205,(R (R Z5677 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2310,Z6890,Z2310,Z2310⟩,Z3469⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5081,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u62 Z1507 62),(R Z5855 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2629,(R Z7323 u83 83),Z2629,Z2629⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R Z5292 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6188,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2878,Z7832,Z2878,Z2878⟩,(R Z4160 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4495 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R Z5504 u117 117),Z1047,Z1047⟩,⟨(R u121 Z2123 121),Z6588,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z343 7),(R (R Z4925 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2407 63),Z6923,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3531⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5133 u36 36) u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u63 Z1566 63),Z5950,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2664 u83 83),(R Z7498 u83 83),(R Z2664 u83 83),(R Z2664 u83 83)⟩,Z3826⟩,⟨⟨(R u65 Z847 65),(R (R Z5353 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6264,Z1895,Z1895⟩,(R Z2930 u128 128),Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4532 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5557 u93 93),Z1103,Z1103⟩,⟨Z2198,Z6680,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),Z5772,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2472,Z6980,Z2472,Z2472⟩,Z3633⟩,⟨⟨Z625,(R Z5172 u114 114),Z625,Z625⟩,⟨Z1659,Z6028,Z1659,Z1659⟩,⟨Z2710,(R Z7612 u83 83),Z2710,Z2710⟩,Z3868⟩,⟨⟨(R Z912 u114 114),Z5375,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1954,(R Z6340 u80 80),Z1954,Z1954⟩,(R u121 Z2956 121),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4379 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R Z5428 u93 93),Z977,Z977⟩,⟨Z2030,(R Z6440 u83 83),Z2030,Z2030⟩,(R u57 Z3022 57)⟩,⟨⟨Z295,(R (R Z4636 u109 109) u117 117),Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R Z5663 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6852,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3390⟩,⟨⟨(R u76 Z478 76),Z5040,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1409 28),(R Z5821 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2563,Z7170,Z2563,Z2563⟩,Z3722⟩,⟨⟨(R u7 Z707 7),(R (R Z5248 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6112 u80 80),Z1729,Z1729⟩,⟨(R u63 Z2830 63),Z7779,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4474 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1017 u83 83) u92 92),(R Z5467 u114 114),(R (R Z1017 u83 83) u92 92),(R (R Z1017 u83 83) u92 92)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6504,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4696 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z5682 u36 36) u100 100) u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6895,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u76 Z522 76),Z5093,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5866,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2635,Z7340,Z2635,Z2635⟩,Z3782⟩,⟨⟨(R u71 Z751 71),(R Z5303 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6212,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7848,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2151,Z6604,Z2151,Z2151⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4940 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1288,Z1288⟩,⟨(R u63 Z2418 63),Z6927,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3566⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5140 u109 109),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z5972 u80 80),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2668,Z7532,Z2668,Z2668⟩,Z3830⟩,⟨⟨Z864,(R (R (R Z5357 u36 36) u100 100) u114 114),Z864,Z864⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6284,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u57 Z2940 57),(R (R Z4266 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4559 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z5563 u93 93) u109 109),Z1109,Z1109⟩,⟨Z2213,Z6708,Z2213,Z2213⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R Z4976 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5777 u114 114),Z1352,Z1352⟩,⟨(R (R Z2480 u46 46) u64 64),Z7003,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5181 u114 114),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),Z6036,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7641,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3876⟩,⟨⟨(R Z916 u114 114),Z5383,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1971,Z6356,Z1971,Z1971⟩,(R u121 Z2960 121),(R (R Z4322 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4340 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u3 3),Z5398,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z267,Z4595,Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5579 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,Z6724,Z2233,Z2233⟩,Z3357⟩,⟨⟨Z447,(R (R Z4995 u36 36) u100 100),Z447,Z447⟩,⟨(R Z1390 u92 92),(R Z5794 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7037,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3677⟩,⟨⟨Z663,Z5201,Z663,Z663⟩,⟨(R u65 Z1692 65),Z6056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7659,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4392 u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R (R Z5446 u36 36) u100 100) u109 109),Z982,Z982⟩,⟨(R Z2053 u36 36),Z6460,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z304 7),(R Z4651 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u32 Z1187 32),(R (R Z5669 u36 36) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u76 Z2275 76),Z6883,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3428⟩,⟨⟨Z483,Z5054,Z483,Z483⟩,⟨Z1459,(R Z5838 u114 114),Z1459,Z1459⟩,⟨(R Z2586 u54 54),Z7267,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3739⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6136,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2842 63),Z7792,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4486 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z5484 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6528,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4904,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R Z5688 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩,⟨⟨Z538,(R (R Z5111 u93 93) u117 117),Z538,Z538⟩,⟨Z1553,Z5898,Z1553,Z1553⟩,⟨Z2647,Z7369,Z2647,Z2647⟩,Z3801⟩,⟨⟨(R u1 Z814 1),(R (R Z5315 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z6236 u80 80),Z1876,Z1876⟩,Z2911,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4507 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1079,(R (R (R Z5530 u36 36) u93 93) u100 100),Z1079,Z1079⟩,⟨Z2183,Z6644,Z2183,Z2183⟩,Z3319⟩,⟨⟨Z387,Z4950,Z387,Z387⟩,⟨(R u28 Z1302 28),(R Z5753 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z6940 u80 80),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3594⟩,⟨⟨Z606,(R Z5157 u109 109),Z606,Z606⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5996,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2677,(R Z7571 u83 83),Z2677,Z2677⟩,Z3858⟩,⟨⟨Z882,Z5363,Z882,Z882⟩,⟨Z1928,(R Z6304 u80 80),Z1928,Z1928⟩,(R (R u57 Z2948 57) u61 61),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4356 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,Z5415,Z970,Z970⟩,⟨(R u7 Z1987 7),(R Z6404 u83 83),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z287,(R Z4623 u109 109),Z287,Z287⟩,⟨(R Z1128 u94 94),(R (R (R Z5655 u36 36) u100 100) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2240,(R Z6806 u83 83),Z2240,Z2240⟩,Z3375⟩,⟨⟨Z460,(R (R Z4999 u36 36) u100 100),Z460,Z460⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5802 u114 114),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u57 Z2509 57),Z7060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨Z687,(R Z5218 u117 117),Z687,Z687⟩,⟨(R u65 Z1700 65),Z6076,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),Z7687,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4404 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z988 28),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2070,Z6476,Z2070,Z2070⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z310 7),Z4663,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u32 Z1197 32),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u76 Z2284 76),Z6887,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3451⟩,⟨⟨Z491,Z5066,Z491,Z491⟩,⟨(R Z1470 u61 61),(R Z5848 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2620,(R Z7298 u80 80),Z2620,Z2620⟩,Z3760⟩,⟨⟨(R u7 Z725 7),Z5283,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6176 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z7810,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4142 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z5500,Z1041,Z1041⟩,⟨(R u121 Z2112 121),Z6577,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z340 7),(R Z4915 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R Z6917 u80 80),Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5130 u36 36) u100 100) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u32 Z1558 32),Z5926,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2661 u83 83),Z7387,(R Z2661 u83 83),(R Z2661 u83 83)⟩,Z3808⟩,⟨⟨(R u1 Z830 1),(R Z5337 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z6252,Z1888,Z1888⟩,(R Z2926 u128 128),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4527,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1100 u54 54),(R (R Z5545 u93 93) u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2188,Z6664,Z2188,Z2188⟩,Z3325⟩,⟨⟨(R u1 Z402 1),(R Z4958 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1339 u94 94),(R Z5761 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2459,Z6975,Z2459,Z2459⟩,Z3615⟩,⟨⟨Z620,(R Z5165 u109 109),Z620,Z620⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6016,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2697,(R Z7602 u83 83),Z2697,Z2697⟩,Z3862⟩,⟨⟨Z901,Z5370,Z901,Z901⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6324 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2953 121),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,(R (R Z5425 u93 93) u114 114),Z974,Z974⟩,⟨(R u7 Z1995 7),(R Z6424 u83 83),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z292,(R Z4630 u109 109),Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,(R Z6817 u83 83),Z2245,Z2245⟩,Z3385⟩,⟨⟨Z472,Z5027,Z472,Z472⟩,⟨(R u28 Z1403 28),(R Z5812 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2522 57),Z7112,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩,⟨⟨(R Z703 u94 94),(R (R Z5229 u93 93) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z6100,Z1706,Z1706⟩,⟨Z2825,Z7769,Z2825,Z2825⟩,(R (R Z4075 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4411 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,Z5459,Z1009,Z1009⟩,⟨(R (R Z2077 u100 100) u103 103),Z6489,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z318 71),(R (R Z4680 u114 114) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1221,(R (R Z5678 u36 36) u100 100),Z1221,Z1221⟩,⟨Z2313,Z6892,Z2313,Z2313⟩,Z3471⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5088 u93 93),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 Z1509 62),(R (R Z5858 u114 114) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2631,Z7334,Z2631,Z2631⟩,Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5294 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6192,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2884,Z7841,Z2884,Z2884⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4496 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z6592,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z344 7),Z4932,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5699 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2411 63),Z6924,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3534⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R Z5134 u36 36) u100 100) u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u63 Z1569 63),Z5956,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2665 u83 83),Z7506,(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3827⟩,⟨⟨(R u65 Z854 65),(R (R Z5354 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z6268,Z1897,Z1897⟩,(R u57 Z2935 57),Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4536,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5559 u93 93) u109 109),Z1105,Z1105⟩,⟨Z2207,Z6684,Z2207,Z2207⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4968 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R Z5774 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6981,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R Z646 u93 93),(R Z5174 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),Z6029,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7621 u83 83),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3873⟩,⟨⟨(R Z913 u114 114),(R Z5376 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1957,(R Z6344 u80 80),Z1957,Z1957⟩,(R u121 Z2957 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z978 28),(R Z5429 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2038,(R Z6444 u83 83),Z2038,Z2038⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z296,(R Z4639 u109 109),Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5665 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2269,Z6855,Z2269,Z2269⟩,Z3417⟩,⟨⟨(R u76 Z479 76),(R Z5042 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5826 u109 109) u114 114),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2576,(R Z7173 u80 80),Z2576,Z2576⟩,Z3732⟩,⟨⟨(R u7 Z710 7),(R (R Z5249 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),(R Z6120 u83 83),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2832,Z7780,Z2832,Z2832⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4475 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u83 83) u92 92),(R Z5469 u117 117),(R (R Z1018 u83 83) u92 92),(R (R Z1018 u83 83) u92 92)⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,Z3105⟩,⟨⟨(R u71 Z327 71),Z4700,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6896,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u76 Z525 76),Z5095,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5869 u117 117),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2640,Z7342,Z2640,Z2640⟩,Z3784⟩,⟨⟨(R Z754 u80 80),Z5305,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6216,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7851,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4502 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5525 u36 36) u93 93) u100 100),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2157 u46 46),Z6612,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4942,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1290 28),(R (R Z5705 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2420 63),Z6931,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3570⟩,⟨⟨Z599,Z5148,Z599,Z599⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5976,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2670,Z7533,Z2670,Z2670⟩,Z3833⟩,⟨⟨Z873,(R (R Z5358 u36 36) u100 100),Z873,Z873⟩,⟨(R (R Z1922 u109 109) u117 117),Z6288,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z2941 57),(R (R Z4267 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4563,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5570 u93 93),Z1112,Z1112⟩,⟨Z2220,Z6709,Z2220,Z2220⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R Z4977 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5784 u117 117),Z1358,Z1358⟩,⟨Z2485,Z7016,Z2485,Z2485⟩,Z3649⟩,⟨⟨Z652,Z5184,Z652,Z652⟩,⟨(R u1 Z1674 1),Z6040,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7653,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3877⟩,⟨⟨Z919,Z5385,Z919,Z919⟩,⟨Z1972,Z6360,Z1972,Z1972⟩,(R u121 Z2961 121),(R (R Z4324 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28047 ok28047)
