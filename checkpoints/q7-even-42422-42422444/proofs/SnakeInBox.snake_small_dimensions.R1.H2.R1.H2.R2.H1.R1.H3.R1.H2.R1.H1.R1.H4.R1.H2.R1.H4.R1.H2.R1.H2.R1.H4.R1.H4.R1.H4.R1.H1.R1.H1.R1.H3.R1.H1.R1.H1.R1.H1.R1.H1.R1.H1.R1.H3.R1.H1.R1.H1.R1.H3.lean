import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940073810214988) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 9150593961442522431532) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 9150612001129799385178) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 7305676342096147333132) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 85769020735512) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 9150666023434607001652) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079629) (lf 134701583761450) (lf 16175079629) (lf 16175079629)) (node (lf 3211543) (lf 972878684514615316) (lf 3211543) (lf 3211543))) (node (node (lf 1187977) (lf 15033171992) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 8486529196882861523002) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 765686706262458376) (lf 1826911) (lf 1826911)) (node (lf 9328574488) (lf 855777391849848858) (lf 9328574488) (lf 9328574488))) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 1026943867054456904) (lf 12819325087) (lf 12819325087)) (node (lf 1108012517094375590) (lf 7453376393276635529224) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035926879670681652) (lf 891813892429758502) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 837768493851426868) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 2039929) (lf 6493929535256949604372) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 918833285130780696) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 126450682888246) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 3162407) (lf 765694402843852822) (lf 3162407) (lf 3162407))) (node (node (lf 29138736029715) (lf 136347495776280) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 53332622901280) (lf 7969714090555602108424) (lf 53332622901280) (lf 53332622901280)) (node (lf 136348502523928) (lf 7453277327278972731424) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 4228128799) (lf 7822230229749414133804) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 8855392030659290234956) (lf 106115221553312) (lf 106115221553312)) (node (lf 60480320979018) (lf 828743704692031500) (lf 60480320979018) (lf 60480320979018)) (node (lf 864793392365174842) (lf 7453277332776530870314) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 2483134469) (lf 1080983766665396314) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1035926877187407924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336164282380) (lf 1103490769752735756) (lf 42336164282380) (lf 42336164282380)) (node (lf 16510730430) (lf 81370839990292) (lf 16510730430) (lf 16510730430))) (node (node (lf 385055) (lf 136347495350296) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 15301640246) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 7969624018563054534664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 6494019608349008805910) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 954848888547098652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 8855464081656258527296) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 85771235967004) (lf 8781541979780278698016) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 53330676293663) (lf 864785691287486508) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336097181763) (lf 131955623329876) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503521126143398363182) (lf 738667307118837772) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 12886040640) (lf 909834889216999492) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 123157382692916) (lf 12416589961) (lf 12416589961)) (node (lf 6375989319) (lf 134703462531098) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 125351037042712) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 918836583665827898) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 5903633718300100444168) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 738678302235164698) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1008892084880998428) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752216242) (lf 1035944469373550664) (lf 12752216242) (lf 12752216242)) (node (lf 1099008066820014244) (lf 8191147077034557440008) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1026915282369413164) (lf 7305703376888051138596) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 123705863938193) (lf 94565114118188) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 131956025983066) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194289) (lf 7305631306099873546252) (lf 16175194289) (lf 16175194289)) (node (lf 123154631229512) (lf 891820485338775620) (lf 123154631229512) (lf 123154631229512))))) (node (node (node (node (lf 286731) (lf 1080976070084001868) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 9150621011627589025888) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108019663920054450) (lf 8781415867995595816972) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1155211) (lf 864785690750451736) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 918839882200645686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131956429406412) (lf 134701986414640) (lf 131956429406412) (lf 131956429406412)) (node (lf 3326231) (lf 7969876226739257507860) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 16107044888) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 918839882200711232) (lf 16174686353) (lf 16174686353)) (node (lf 1576312102422429726) (lf 891787497707880456) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 112159514787864) (lf 107759119400986) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 17594132414484) (lf 8412724189696705167388) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584112) (lf 1035953265466703944) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755045) (lf 8781541966586139164680) (lf 66527500755045) (lf 66527500755045)) (node (lf 102263909990454) (lf 101166210678822) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 7822284277342989189172) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385855918090) (lf 1103472077786349576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121139288) (lf 7969669061156398088212) (lf 8121139288) (lf 8121139288))) (node (node (lf 112711552835717) (lf 1008905279020367896) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 954875276826345526) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 134706147213416) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863))) (node (node (lf 29138736029701) (lf 7822194192156302082076) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557179412) (lf 123158187999296) (lf 3557179412) (lf 3557179412)) (node (lf 15101321433) (lf 6272631650169745866760) (lf 15101321433) (lf 15101321433)) (node (lf 85771235541020) (lf 882806692772347936) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 6375596059) (lf 810742498040643628) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 7453151215494289850380) (lf 16175177957) (lf 16175177957)) (node (lf 954865384912748602) (lf 909828291207708714) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 4630814725) (lf 1035951068926492768) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 7822338320538517733428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 1103469879568367636) (lf 13758980237) (lf 13758980237)) (node (lf 3187075) (lf 6493974571253223391252) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 105557948629016) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 16643981366) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 5534689829625983565832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162439) (lf 792716004769005590) (lf 3162439) (lf 3162439))) (node (node (lf 7822230220957683957892) (lf 9150422815860589019164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 9150666030031676768320) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (node (lf 94567328563244) (lf 1071944679627227168) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 35736342700049) (lf 8043645201829859950636) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 9150566961834990714964) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194287) (lf 101164465209356) (lf 16175194287) (lf 16175194287)) (node (lf 1035933476740448320) (lf 999907981276201030) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1122439) (lf 136348770959466) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 131953475846196) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695943) (lf 134700912672800) (lf 1695943) (lf 1695943)) (node (lf 3293453) (lf 7010528441314304147476) (lf 3293453) (lf 3293453))) (node (node (lf 1140957193) (lf 136347495497752) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 1008908577555415098) (lf 62126769446929) (lf 62126769446929)) (node (lf 16644833497) (lf 6493929528659879837704) (lf 16644833497) (lf 16644833497)) (node (lf 3342697) (lf 882793492458504218) (lf 3342697) (lf 3342697))) (node (node (lf 48929945346057) (lf 7822338307344378200092) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 14630469704) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 891813890416492552) (lf 61029942616103) (lf 61029942616103)) (node (lf 1080958477897957420) (lf 882806693040783396) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 1008894837821505680) (lf 9150503889449974857772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026932878448541828) (lf 15033253984) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 6272631652368769122316) (lf 974931) (lf 974931)) (node (lf 125353654517832) (lf 909835983359918150) (lf 125353654517832) (lf 125353654517832))))) (node (node (node (node (lf 548899) (lf 1008922874092453972) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 12080037940) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 8855473108646722584676) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007221) (lf 792710507210866700) (lf 2007221) (lf 2007221))) (node (node (lf 24740957921293) (lf 11543085080) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 1080969471201902646) (lf 1417261) (lf 1417261)) (node (lf 131956429406352) (lf 134704671424600) (lf 131956429406352) (lf 131956429406352)) (node (lf 3277083) (lf 7969885233938512265236) (lf 3277083) (lf 3277083))) (node (node (lf 3422740499) (lf 1080983764853276696) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 1008911876090298432) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 74773770223624) (lf 15101321423) (lf 15101321423)) (node (lf 119856096296984) (lf 7969732118148251156512) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 87971467526284) (lf 8486529180390187106332) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362469408) (lf 126450951569480) (lf 4362469408) (lf 4362469408)) (node (lf 66527500755017) (lf 999873891047030792) (lf 66527500755017) (lf 66527500755017)) (node (lf 116557561364534) (lf 7453376409769309945894) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 1597603) (lf 16107266160) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 8855301945472603127860) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 1103489669972656136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1121531563521802424) (lf 765693303332225044) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046280383705464964) (lf 1080962874132037656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 1117004865827602486) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734747664404) (lf 5903588682303826657288) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260715) (lf 7453205264187376533526) (lf 3260715) (lf 3260715))) (node (node (lf 83418980840616371454885892) (lf 810733699665920028) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709958062240) (lf 7969732104954111623176) (lf 123709958062240) (lf 123709958062240)) (node (lf 918820095219302428) (lf 7305793446681575456800) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 10805829783) (lf 954857684640120876) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (node (lf 1026922976333217803) (lf 7969876238833885413418) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 13221568645) (lf 1080987065200279648) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 13758931085) (lf 134702523645972) (lf 13758931085) (lf 13758931085)) (node (lf 3318163) (lf 7305631310497920057364) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 105560230330392) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1026943867054456886) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 828743704423596040) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293511) (lf 855766399552307222) (lf 3293511) (lf 3293511))) (node (node (lf 10256524826167014998022) (lf 8412580074508629049372) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 1035940071326974024) (lf 1531963) (lf 1531963)) (node (lf 55531914428452) (lf 7305676339897124077576) (lf 55531914428452) (lf 55531914428452)) (node (lf 94567060275244) (lf 828755800930730020) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 87046200935750735069642768) (lf 9150449846254446313516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926090784102505085681668) (lf 8486529211176512684116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974385) (lf 909804095509053452) (lf 1974385) (lf 1974385)) (node (lf 1116998270033264704) (lf 111063023288394) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 1122313) (lf 864776894657298456) (lf 1122313) (lf 1122313)) (node (lf 25841543503907) (lf 8855419039062914973748) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972619) (lf 134701181108260) (lf 14966972619) (lf 14966972619)) (node (lf 3260687) (lf 828759098391920660) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 1117004865827602456) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1080966172667084858) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083914) (lf 7305586267904576503816) (lf 51683154083914) (lf 51683154083914)) (node (lf 3252619) (lf 87967909806106) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233353) (lf 116558702215196) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 868424) (lf 34638576148527) (lf 34638576148527)) (node (lf 65427854647335) (lf 101164197412872) (lf 65427854647335) (lf 65427854647335)) (node (lf 864790093830291508) (lf 8191246171619522560036) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 1008911880453062800) (lf 119858310889516) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 15435907174) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987)) (node (lf 136348770959432) (lf 972888577166475338) (lf 136348770959432) (lf 136348770959432))))) (node (node (node (node (lf 1204357) (lf 116557561544788) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1080962874132054068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 9150666049822886068324) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798647) (lf 891789699013197836) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 94565113888792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 589878) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1103492972534120516) (lf 14698586323) (lf 14698586323)) (node (lf 3244321) (lf 972858890352525332) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 1117015860944044056) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1116998268757803072) (lf 12550840499) (lf 12550840499)) (node (lf 1008928926708908190) (lf 828750301493461000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 126452897726488) (lf 6494019613846566944800) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 87971467526284) (lf 9150620974244193681436) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115288670369) (lf 136347495776328) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313)) (node (lf 123154631229494) (lf 828759099868315690) (lf 123154631229494) (lf 123154631229494)))) (node (node (node (lf 1409359877) (lf 1008926172627337306) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 12080185396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 134699302060040) (lf 1679437) (lf 1679437)) (node (lf 16577847487) (lf 882786895388688404) (lf 16577847487) (lf 16577847487))) (node (node (lf 385041) (lf 112155286749208) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 116555346772022) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 6493884492663606050824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 6272631657866327261206) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 810733701947621404) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296319124) (lf 8412724209487914467392) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6778806339) (lf 6272640657369000624136) (lf 6778806339) (lf 6778806339)) (node (lf 1008892087766876188) (lf 882793494874718240) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 14966579351) (lf 94565113970732) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116994971498381370) (lf 7969876242132420296752) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 11074183301) (lf 125351439925259) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 954862084163272756) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 1103489670912180246) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 6272631656766815633428) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 116553870278680) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1117024657037197366) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 7969660047360073564168) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342667) (lf 882787997316579350) (lf 3342667) (lf 3342667))) (node (node (lf 86871553228934) (lf 918820090991411228) (lf 86871553228934) (lf 86871553228934)) (node (lf 34088820293658) (lf 14227767368) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099008066820260036) (lf 7010555456314998652936) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 11543863340) (lf 7969759141945038684196) (lf 11543863340) (lf 11543863340))) (node (node (lf 106113677910173) (lf 981879282807144492) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311491) (lf 1117009263874359380) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584202800) (lf 6272613637970259607564) (lf 7584202800) (lf 7584202800)) (node (lf 116557561364552) (lf 1071975470918910040) (lf 116557561364552) (lf 116557561364552)))) (node (node (node (lf 9740205143286557491204) (lf 10469212184) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831861283) (lf 1026919678201331764) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 134701315325990) (lf 16040845519) (lf 16040845519)) (node (lf 3195157) (lf 855785094202769428) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 116555346771992) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (node (lf 14899962066) (lf 675614717875765256) (lf 14899962066) (lf 14899962066)) (node (lf 85770966892568) (lf 765703198936973338) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 85231410240267290920763402) (lf 8855392004271011168284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 1026940568519524424) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191)) (node (lf 12080021515) (lf 828759099599880230) (lf 12080021515) (lf 12080021515))) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 136355548954736) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007251) (lf 6494019602851450667020) (lf 2007251) (lf 2007251)) (lf 981896878281670732))))) (node (node (node (node (node (lf 155653) (lf 112157300195339) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8486529189186280128556) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 9150666044325327929434) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 1080949679992307736) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 102259413696566) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101173905) (lf 134702523875376) (lf 15101173905) (lf 15101173905)) (node (lf 3227927) (lf 101165002719252) (lf 3227927) (lf 3227927))) (node (node (lf 11879587985) (lf 15301640216) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8855464078357723643962) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690034767) (lf 792708304429334536) (lf 53332690034767) (lf 53332690034767)) (node (lf 102263909990424) (lf 101166881308698) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 18143888236557) (lf 10469851164) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 123152416637000) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720617126) (lf 7969885227341442498568) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 98965375500340) (lf 909828290939273254) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 9150422829054728552500) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 1103463281693196296) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528440295513) (lf 828744804740546580) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 112710479126669) (lf 954862082686615576) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577771) (lf 7114129462) (lf 130304007577771) (lf 130304007577771)) (node (lf 981901281160872082) (lf 134703462809670) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211559) (lf 101165136298006) (lf 3211559) (lf 3211559))) (node (node (lf 29139004465171) (lf 1117024657037197336) (lf 29139004465171) (lf 29139004465171)) (node (lf 837768498751226002) (lf 954868681233039424) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510329888) (lf 8191075019440519381000) (lf 6510329888) (lf 6510329888)) (node (lf 136348770959384) (lf 7969786161343779700768) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 6375612447) (lf 98967589650476) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 60480320978986) (lf 7010429357724455305228) (lf 60480320978986) (lf 60480320978986)) (node (lf 102263910105146) (lf 7969786166841337839658) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 98963160629300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167939596) (lf 1103500665357533196) (lf 5167939596) (lf 5167939596)) (node (lf 16510599358) (lf 6051252713483388846100) (lf 16510599358) (lf 16510599358))) (node (node (lf 647199) (lf 102259413696536) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 15435874358) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 8190984947447971807240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195205) (lf 828755799991205910) (lf 3195205) (lf 3195205))) (node (node (lf 954848892909928580) (lf 1026906483658768412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531458844581576742) (lf 9150611986836148224064) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (node (lf 1080949681804935196) (lf 909815092638990368) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 35736342732825) (lf 7527136367765052981292) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505150531) (lf 136353669906516) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175194343) (lf 747674506507796492) (lf 16175194343) (lf 16175194343)) (node (lf 981890281211904064) (lf 972885284000301124) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 188423) (lf 126453166194790) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 125356405981236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731143) (lf 16442523674) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 747678908983590932) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 126450682888216) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 954865381221662778) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034163412) (lf 6051207670890045292552) (lf 15034163412) (lf 15034163412)) (node (lf 3342687) (lf 765699900402040858) (lf 3342687) (lf 3342687))) (node (node (lf 48929945346069) (lf 1026906483658915868) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752216234) (lf 116555346772040) (lf 12752216234) (lf 12752216234)) (node (lf 1892455) (lf 792708308187611144) (lf 1892455) (lf 1892455)) (node (lf 1035922481624170540) (lf 7453277329477995986980) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 123708011454621) (lf 1080958476085690412) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 136354072559706) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177905) (lf 7453205258689818394636) (lf 16175177905) (lf 16175177905)) (node (lf 125351037042695) (lf 7969903274725300846660) (lf 125351037042695) (lf 125351037042695))))) (node (node (node (node (lf 548875) (lf 1117004865827602439) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 98960878780468) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1080987063388291168) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 7010555458514021908492) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 94562832187416) (lf 1400971) (lf 1400971)) (node (lf 837765199746654346) (lf 12885426230) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123159128408208) (lf 134703329247300) (lf 123159128408208) (lf 123159128408208)) (node (lf 3162395) (lf 8191237155624174780436) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 16643981336) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 954868679756546112) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025195727) (lf 909801896485797896) (lf 123710025195727) (lf 123710025195727)) (node (lf 116557561364504) (lf 108858631045146) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 15944663597068) (lf 1008892085552283676) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584096) (lf 125351439925320) (lf 4362584096) (lf 4362584096)) (node (lf 57731273498697) (lf 8191264170624869285896) (lf 57731273498697) (lf 57731273498697)) (node (lf 105562444922934) (lf 1071957877524906022) (lf 105562444922934) (lf 105562444922934)))) (node (node (node (lf 1597579) (lf 15436177510) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121024600) (lf 675621314945531924) (lf 8121024600) (lf 8121024600))) (node (node (lf 112711552966797) (lf 1026919677798285336) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 13690830902) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547396) (lf 5460866824533992112136) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326247) (lf 828750302432985110) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 8264916049926136627228) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140413874196) (lf 125357211287616) (lf 29140413874196) (lf 29140413874196)) (node (lf 123710025179297) (lf 6493992579054663139336) (lf 123710025179297) (lf 123710025179297)) (node (lf 837755301926486044) (lf 891813892027105312) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 4228112407) (lf 9150395803058917769260) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933)) (node (lf 12483387450) (lf 972878685991010346) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 9463472261) (lf 123154362876000) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 8043699249423435006004) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1103472078591655956) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 954868679756480536) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1008926169741606966) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 666607513386516488) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211591) (lf 882806692101259286) (lf 3211591) (lf 3211591))) (node (node (lf 954862087519248516) (lf 864776895194464284) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 954875276826345544) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 6494019600652427411464) (lf 57731139018789) (lf 57731139018789)) (node (lf 837764098019508268) (lf 6272640672762163413028) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 53330676293657) (lf 8265006130714777223212) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911055) (lf 855760899175301132) (lf 16040911055) (lf 16040911055)) (node (lf 105562445267008) (lf 108864000032838) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 1237127) (lf 1117024658312331376) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 136351522422836) (lf 101166882275464) (lf 101166882275464)) (node (lf 1827023) (lf 1103489671851704356) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 7305676346494193844244) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 954875276826345496) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 1026922976333332538) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007636) (lf 828744803935240200) (lf 136354476007636) (lf 136354476007636)) (node (lf 3285391) (lf 891800691847462938) (lf 3285391) (lf 3285391))) (node (node (lf 18143619751945) (lf 8412634117704157593628) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 15033172040) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 909828288926007304) (lf 57731273252903) (lf 57731273252903)) (node (lf 1116987274916986924) (lf 101166076461092) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 1008911880453079196) (lf 116559775957036) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276495052932) (lf 136354475212896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 828752500785184780) (lf 974899) (lf 974899)) (node (lf 126452897726536) (lf 8781560015069509140550) (lf 126452897726536) (lf 126452897726536))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937272333533268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 981883680853508148) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023543) (lf 101164465848332) (lf 2023543) (lf 2023543))) (node (node (lf 42333143932933) (lf 981879282806915096) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055131685) (lf 1116998268757737526) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429389968) (lf 16443179112) (lf 131956429389968) (lf 131956429389968)) (node (lf 3326235) (lf 8191246162823429537812) (lf 3326235) (lf 3326235))) (node (node (lf 5570224147) (lf 1026943867054456856) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 1026926274868215872) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 6051252706886319079432) (lf 15101321375) (lf 15101321375)) (node (lf 123154631229464) (lf 738678306798600224) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 10738704532) (lf 1026906484061798428) (lf 10738704532) (lf 10738704532)) (node (lf 106115691389105) (lf 1080990361923141704) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 5534689831825006821388) (lf 66528037642341) (lf 66528037642341)) (node (lf 1105974) (lf 891803992664358950) (lf 1105974) (lf 1105974)))) (node (node (node (lf 7158066364012550996100) (lf 16643981319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 9150449850652492824628) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 1103490769484300296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007277) (lf 792714901499101204) (lf 2007277) (lf 2007277))) (node (node (lf 7527046286980976582794) (lf 1116991671687872536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 14227767350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48384216432660) (lf 6051162634893771505672) (lf 48384216432660) (lf 48384216432660)) (node (lf 3309867) (lf 7969714098252183502870) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 136352327729216) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 8191093033839028895752) (lf 1859683) (lf 1859683)) (node (lf 954848892238331932) (lf 7453367399271520305184) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 12819112095) (lf 11543167020) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 675616911664529420) (lf 15906480301) (lf 15906480301)) (node (lf 1026922978950807610) (lf 909828291610361904) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 10000375941) (lf 1117015861950873696) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 8265096207105371308084) (lf 12416508069) (lf 12416508069)) (node (lf 15906480269) (lf 1103489670777962516) (lf 15906480269) (lf 15906480269)) (node (lf 3326211) (lf 7453205263087864905748) (lf 3326211) (lf 3326211))) (node (node (lf 1302667) (lf 1080969471201902616) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 123152416636982) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 7231790284410349322248) (lf 66526426865689) (lf 66526426865689)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663))) (node (node (lf 10256632915856673923078) (lf 864776897476165660) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 112157300195400) (lf 34638576050203) (lf 34638576050203)) (node (lf 57181383196708) (lf 7453250292487068925960) (lf 57181383196708) (lf 57181383196708)) (node (lf 94567328710700) (lf 7010528450110397169700) (lf 94567328710700) (lf 94567328710700))) (node (node (lf 87046201075363972919820304) (lf 918828887084433452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 8855464092651374805076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856913457) (lf 972854491231764492) (lf 62129856913457) (lf 62129856913457)) (node (lf 112159246352456) (lf 1071967774337515594) (lf 112159246352456) (lf 112159246352456)))) (node (node (node (lf 9739988966106397196292) (lf 85766739034136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 8412724202890844700724) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 134702523793446) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 7010555462912068419604) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 14227767320) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 1116994970222919738) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083866) (lf 7453160220494521352200) (lf 51683154083866) (lf 51683154083866)) (node (lf 3187075) (lf 765702099425329178) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 16107044936) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143526599) (lf 1071957875511640072) (lf 131407143526599) (lf 131407143526599)) (node (lf 98965375221812) (lf 6494019617145101828134) (lf 98965375221812) (lf 98965375221812))) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 131956831289446) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 64877763379250) (lf 738667311682322444) (lf 64877763379250) (lf 64877763379250)) (node (lf 954875280248963148) (lf 1071967769371410506) (lf 954875280248963148) (lf 954875280248963148))))) (node (node (node (node (lf 1335429) (lf 1080980468130512980) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1116991671687888948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 675621309711040532) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 1080958476085461016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309604) (lf 119852807815222) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916739) (lf 1103500669115629636) (lf 14295916739) (lf 14295916739)) (node (lf 3277089) (lf 999880488116797460) (lf 3277089) (lf 3277089))) (node (node (lf 14161207443) (lf 1080989262411497496) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 112163071557696) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 7231844327605877866504) (lf 1843297) (lf 1843297)) (node (lf 9329000472) (lf 7305676353091263610912) (lf 9329000472) (lf 9329000472))) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1117024657037197384) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196226605860044900) (lf 6124985642184786214924) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 9329000502) (lf 7010555475006696325162) (lf 9329000502) (lf 9329000502)))) (node (node (node (lf 2483101701) (lf 1026940571136852058) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 981883680853655604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577716415) (lf 891794094777647124) (lf 16577716415) (lf 16577716415))) (node (node (lf 647185) (lf 442392) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1117009263874179126) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 7010393326728413020168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 1008911876761583680) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7181492323) (lf 6494001586253917896712) (lf 7181492323) (lf 7181492323)) (node (lf 1026906486007955484) (lf 7453376406470775062560) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 14966841503) (lf 1116987273641377836) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 6493929530858903093260) (lf 62129856929871) (lf 62129856929871)) (node (lf 918839882200645643) (lf 972874283515314224) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 13221666949) (lf 125353654567012) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 8855392017465150701620) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 1103490770423824406) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 589848) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 864793387868880954) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 8191020976244990836744) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178841) (lf 7969885235038023893014) (lf 3178841) (lf 3178841))) (node (node (lf 10134634630) (lf 954848888547246108) (lf 10134634630) (lf 10134634630)) (node (lf 32438948806682) (lf 981901273039798344) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099008066820260004) (lf 7305703361494888349704) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 981879286095626284) (lf 765702103586127908) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 123705863954589) (lf 1008900880974020652) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 9150666041026793046100) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584153648) (lf 828750301761896460) (lf 7584153648) (lf 7584153648)) (node (lf 1105992) (lf 130854232637544) (lf 1105992) (lf 1105992)))) (node (node (node (lf 9740205143287027277830) (lf 981870486713761816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 8855464075059188760628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101190349) (lf 1103512761730449446) (lf 15101190349) (lf 15101190349)) (node (lf 3227925) (lf 882806691967041556) (lf 3227925) (lf 3227925))) (node (node (lf 1187981) (lf 1080980466318344216) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 12483117114) (lf 12953460909) (lf 12953460909)) (node (lf 14899962058) (lf 720650709317664776) (lf 14899962058) (lf 14899962058)) (node (lf 85771235328024) (lf 101166210138138) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 119853881704520) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846534) (lf 7969876220142187741192) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 981883684142137396) (lf 8781442903887011250214) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 11208532131) (lf 981879283881033772) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 8486529214475047567450) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219)) (lf 1008918476045942860))))) (node (node (node (node (node (lf 286725) (lf 112159515033676) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1026943867457142880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 7969759128750899150860) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 1116978477548142616) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 1116994970222805046) (lf 102816082649251) (lf 102816082649251)) (node (lf 16174915729) (lf 1103490772168654896) (lf 16174915729) (lf 16174915729)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 15435874328) (lf 1319057) (lf 1319057)) (node (lf 12953460881) (lf 9150611983537613340730) (lf 12953460881) (lf 12953460881)) (node (lf 12913153249393756454942) (lf 101164196773896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 105562444922904) (lf 12348882970) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080987063388209224) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 8191246156226359771144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1080962875944468532) (lf 972878685722574886) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1597575) (lf 15301959780) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 864790089333997620) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1103464381204840456) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528373178456) (lf 7010438369321756573716) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 112711552868493) (lf 12080021528) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 131948912115766) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1103512763877933126) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 972859988789903382) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9150539929242110165056) (lf 1482805) (lf 1482805)) (node (lf 53332622901280) (lf 720650714149552136) (lf 53332622901280) (lf 53332622901280)) (node (lf 774704907143184412) (lf 792721502327144480) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 60480320782378) (lf 7231790286609372577804) (lf 60480320782378) (lf 60480320782378)) (node (lf 918836583665713163) (lf 792726999885283370) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 2483200005) (lf 1026943869671735392) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1080962874132201524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980293) (lf 134699570495500) (lf 13758980293) (lf 13758980293)) (node (lf 15973728446) (lf 6125039689778361270292) (lf 15973728446) (lf 15973728446))) (node (node (lf 647215) (lf 12482723864) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 868406) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070629994644) (lf 630578721601978376) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227973) (lf 7453250300183650320406) (lf 3227973) (lf 3227973))) (node (node (lf 954862087519248530) (lf 85769020948508) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 531458844581576726) (lf 9150620994035402981440) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15504007363) (lf 8191102041038283653128) (lf 15504007363) (lf 15504007363)) (node (lf 1116978478823964700) (lf 972865487422292000) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 53328528777241) (lf 7822284272944942678060) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 981901274113589332) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192058031) (lf 765688905285713932) (lf 132507192058031) (lf 132507192058031)) (node (lf 1026926274868150283) (lf 909835988728627270) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 319495) (lf 1117019160485757030) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 126455917625396) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 1103489671583268896) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 6494019607249497178132) (lf 3244301) (lf 3244301))) (node (node (lf 7600842271574581133446) (lf 7114129432) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 12482838586) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 6124994647185017716744) (lf 136354476007636) (lf 136354476007636)) (node (lf 3228009) (lf 101165807435802) (lf 3228009) (lf 3228009))) (node (node (lf 18143619768329) (lf 85769021095964) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550815914) (lf 1080980466318344264) (lf 12550815914) (lf 12550815914)) (node (lf 65428391796839) (lf 8781442887394336833544) (lf 65428391796839) (lf 65428391796839)) (node (lf 94565113888779) (lf 7969786163542802956324) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 123708011454609) (lf 1116987273641525292) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839618) (lf 125359358771296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507124990128) (lf 7969714092754625363980) (lf 132507124990128) (lf 132507124990128)) (node (lf 125353386082376) (lf 972885278631592004) (lf 125353386082376) (lf 125353386082376))))) (node (node (node (node (lf 286739) (lf 1117004867103031372) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 918833285130797108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1117015860944126048) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007269) (lf 7305703363693911605260) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 918828887084204056) (lf 1663115) (lf 1663115)) (node (lf 837764100167843978) (lf 1026926274868150326) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131955221430416) (lf 134703463465030) (lf 131955221430416) (lf 131955221430416)) (node (lf 3195163) (lf 882786897804951572) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 1026940568519524376) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 12885491776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321435) (lf 972852292208508936) (lf 15101321435) (lf 15101321435)) (node (lf 1105944) (lf 118754235842586) (lf 1105944) (lf 1105944))) (node (node (lf 17594132365324) (lf 8855446047466539712540) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738289045536) (lf 1080989262411497544) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642343) (lf 909801898499457032) (lf 66528037642343) (lf 66528037642343)) (node (lf 4832280583) (lf 7969876236634862157862) (lf 4832280583) (lf 4832280583)))) (node (node (node (lf 1335443) (lf 1138794) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 8412580087702768582708) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 1103475376321282056) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905708437720) (lf 720657306387431444) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6346382602072256233604) (lf 1035926877187244056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 981896874993221686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48384216547348) (lf 5534653800828964536328) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162411) (lf 7231844335302459260950) (lf 3162411) (lf 3162411))) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557064724) (lf 126456722931776) (lf 3557064724) (lf 3557064724)) (node (lf 15101321377) (lf 7305649318299359805448) (lf 15101321377) (lf 15101321377)) (node (lf 864776899690758172) (lf 972878685319921696) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 6375596055) (lf 94562832269356) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 8191020978444014092300) (lf 16175177901) (lf 16175177901)) (node (lf 981886982677020730) (lf 101166479114282) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 10000343173) (lf 123154631311456) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 8412634130898297126964) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 1103475377126588436) (lf 130305886871693) (lf 130305886871693)) (node (lf 3227907) (lf 7010483405318030360596) (lf 3227907) (lf 3227907))) (node (node (lf 1302673) (lf 12885426200) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 119853881704502) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 5903624711100845686792) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227975) (lf 972878684648833046) (lf 3227975) (lf 3227975))) (node (node (lf 30238650343447) (lf 7822284264148849655836) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688377) (lf 13690830920) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 828755799051681800) (lf 57181383442500) (lf 57181383442500)) (node (lf 864785695783780396) (lf 828753601907441700) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 53330676293649) (lf 864785693569187884) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128261) (lf 1008922871877861460) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911023) (lf 882782497342177292) (lf 16040911023) (lf 16040911023)) (node (lf 1080969473014235200) (lf 1071965575314260038) (lf 1080969473014235200) (lf 1080969473014235200)))) (node (node (node (lf 1368199) (lf 774704900767711256) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 8412697181293080428596) (lf 101166882259080) (lf 101166882259080)) (node (lf 1958095) (lf 1103490771363348516) (lf 1958095) (lf 1958095)) (node (lf 3211535) (lf 7969759133148945661972) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 981896874993221656) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1035930175722291258) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 7010438362724686807048) (lf 1794139) (lf 1794139)) (node (lf 3309935) (lf 909815090625380378) (lf 3309935) (lf 3309935))) (node (node (lf 48930482233365) (lf 8486421093999130017820) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211759) (lf 15301640264) (lf 35738356211759) (lf 35738356211759)) (node (lf 56631493189671) (lf 972878683709308936) (lf 56631493189671) (lf 56631493189671)) (node (lf 98965375074356) (lf 7305793448880598712356) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 8265006124671624773776) (lf 954857686116761644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 131956697071716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 7305649320498383061004) (lf 811091) (lf 811091)) (node (lf 126453166161992) (lf 972886378143219782) (lf 126453166161992) (lf 126453166161992))))) (node (node (node (node (lf 1106053) (lf 1026937272601968724) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 1008905279020384308) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1080989262411546724) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 1008900880973791256) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 112155286896694) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 134706147819630) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 891794097059708948) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 123152416636952) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 105560230395968) (lf 3557187603) (lf 3557187603)) (node (lf 14967070927) (lf 6272613635771236352008) (lf 14967070927) (lf 14967070927)) (node (lf 125353386082328) (lf 828753601639006240) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 10738704524) (lf 8855464061865049227292) (lf 10738704524) (lf 10738704524)) (node (lf 106115691389089) (lf 1117019159478976584) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454227529) (lf 666609712409772044) (lf 62129454227529) (lf 62129454227529)) (node (lf 1138742) (lf 909818391173873702) (lf 1138742) (lf 1138742)))) (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 918833285130944564) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 1103492968507588616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1999084) (lf 101165002080276) (lf 1999084) (lf 1999084))) (node (node (lf 7527046286980775231620) (lf 105557411676184) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 981901273039798326) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 6124949611188743929864) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178801) (lf 8191075027137100775446) (lf 3178801) (lf 3178801))) (node (node (lf 117108525670547) (lf 8412526031313100505116) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 981890278997311552) (lf 101716973625493) (lf 101716973625493)) (node (lf 6913040483) (lf 738665112659066888) (lf 6913040483) (lf 6913040483)) (node (lf 10470121500) (lf 7969876233336327274528) (lf 10470121500) (lf 10470121500))) (node (node (lf 14966595743) (lf 981879282806997036) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 9150666036628746534988) (lf 14161600707) (lf 14161600707)) (node (lf 1080994217999302828) (lf 5903633720499123699724) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 102263910383674) (lf 101166881767472) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 11074117765) (lf 1117015862219309152) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 8412670159695316156468) (lf 12416589991) (lf 12416589991)) (node (lf 130305886822541) (lf 1103490770289606676) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 1116998268757737496) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1117015860944044086) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162443) (lf 7969876227838769135638) (lf 3162443) (lf 3162443))) (node (node (lf 10256632915856606773254) (lf 8855301932278463594524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 1080976068271767624) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909316706469) (lf 8191120055436793167880) (lf 125909316706469) (lf 125909316706469)) (node (lf 918828887084204043) (lf 7305676355290286866468) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 87046201075363972919787536) (lf 954857684640268332) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115941660810297348) (lf 9150611997831264501844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584202856) (lf 76972793479180) (lf 7584202856) (lf 7584202856)) (node (lf 112159514787912) (lf 999917876880851032) (lf 112159514787912) (lf 112159514787912)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1008905279691817012) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 1103489671985922086) (lf 14966972615) (lf 14966972615)) (node (lf 3326223) (lf 7969786154746709934100) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 1026937269984591896) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 9150503897146556252218) (lf 12953460911) (lf 12953460911)) (node (lf 51683154018330) (lf 7969669054559328321544) (lf 51683154018330) (lf 51683154018330)) (node (lf 3219847) (lf 792723697592205338) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 16643981384) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407143526567) (lf 7305766411889671651336) (lf 131407143526567) (lf 131407143526567)) (node (lf 918833289358835764) (lf 828755801064947750) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 2617548835) (lf 11543593004) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 136354877866086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 6272640659568023879692) (lf 2023669) (lf 2023669)) (node (lf 13691314252) (lf 999917871512141912) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 837768491569725492) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 9150666050922397696102) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130791) (lf 5903633724897170210836) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098442) (lf 1116987273641295896) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299309580) (lf 123151745351734) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916691) (lf 134703328591940) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 1071938082557460500) (lf 3195173) (lf 3195173))) (node (node (lf 945853788350218387) (lf 1117018059967332376) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12148170899) (lf 9150503900445091135552) (lf 12148170899) (lf 12148170899)) (node (lf 53332690018337) (lf 7305631303900850290696) (lf 53332690018337) (lf 53332690018337)) (node (lf 131950455947288) (lf 765699904562872352) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 2214846491) (lf 9150666010240467468316) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 8043735291414593568844) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282160193960349040712) (lf 6272559594774731063308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 131950724382774) (lf 7231916403891613597738) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 4630585349) (lf 1035947770391609434) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 1008905279020531764) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167988804) (lf 1103463281961631756) (lf 5167988804) (lf 5167988804)) (node (lf 16040845503) (lf 909808493555564564) (lf 16040845503) (lf 16040845503))) (node (node (lf 385035) (lf 7113981976) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 14630469686) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109380) (lf 7305541231908302716936) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244351) (lf 7969732112650693017622) (lf 3244351) (lf 3244351))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 8855446067257749012544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181459523) (lf 828753600028393480) (lf 7181459523) (lf 7181459523)) (node (lf 1026906486276390940) (lf 8191246169420499304480) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 1318945) (lf 837764093523214380) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 126458065109076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 7969669056758351577100) (lf 62129856929839) (lf 62129856929839)) (node (lf 918839886428602432) (lf 104465953521726) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 13221798021) (lf 1080989262411497483) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 134700241584150) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 738671709728833556) (lf 3293449) (lf 3293449))) (node (node (lf 1695879) (lf 119852807815192) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 12691900403601361141784) (lf 666607518621007880) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162463) (lf 8191246163922941165590) (lf 3162463) (lf 3162463))) (node (node (lf 10604437638) (lf 10469572636) (lf 10604437638) (lf 10604437638)) (node (lf 105015911276715) (lf 1008922871206674504) (lf 105015911276715) (lf 105015911276715)) (node (lf 1099004218327990436) (lf 7453277314084833198088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1008900883859898412) (lf 8781415881189735350308) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 123708011454623) (lf 1026915279751938092) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175194349) (lf 7010483400919983849484) (lf 16175194349) (lf 16175194349)) (node (lf 1138760) (lf 7969885260326791331908) (lf 1138760) (lf 1138760)))) (node (node (node (lf 79174032212100) (lf 1026906483658555416) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1080962874132480052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932173) (lf 1103489672254357546) (lf 16174932173) (lf 16174932173)) (node (lf 3326229) (lf 891813891221798932) (lf 3326229) (lf 3326229))) (node (node (lf 10805715081) (lf 1117009263874179096) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 136351925076026) (lf 11879686289) (lf 11879686289)) (node (lf 14698561738) (lf 738665108095582216) (lf 14698561738) (lf 14698561738)) (node (lf 94567328481304) (lf 792726996127137818) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 1080983764853276744) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 8191237149027105013768) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1008905281906409524) (lf 855785095410728998) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 11476967587) (lf 9150566939844758159404) (lf 11476967587) (lf 11476967587)) (node (lf 113263053914246) (lf 1026940568922259546) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 548869) (lf 1080976068271767563) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1116987273641803820) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 9150612004428334268512) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 765688909446594572) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 810742494416699416) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 105557948629046) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079569) (lf 1103500667773452336) (lf 16175079569) (lf 16175079569)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463))) (node (node (lf 1450129) (lf 868376) (lf 1450129) (lf 1450129)) (node (lf 16174817457) (lf 9150666026733141884986) (lf 16174817457) (lf 16174817457)) (node (lf 12913153249393756454942) (lf 855758700152045576) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 9328721944) (lf 972885277557686298) (lf 9328721944) (lf 9328721944))) (node (node (lf 18143888187405) (lf 981870487788011548) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1117015860944044104) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 891787499989942280) (lf 62129454243941) (lf 62129454243941)) (node (lf 1116991672963498036) (lf 999900283486847014) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1204363) (lf 15436144742) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 7527136372163099492404) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 1103469878763061256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121139304) (lf 7305586274501646270484) (lf 8121139304) (lf 8121139304))) (node (node (lf 95118293049477) (lf 981883680853491736) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 136347495497782) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 134704670769240) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260711) (lf 82470351618070) (lf 3260711) (lf 3260711))) (node (node (lf 46731190542357) (lf 7084324429206577840156) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557179428) (lf 119859653066816) (lf 3557179428) (lf 3557179428)) (node (lf 6510280736) (lf 8781370829800298774536) (lf 6510280736) (lf 6510280736)) (node (lf 810733704162213916) (lf 8781442900588476366880) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 58830449360938) (lf 7305577262904345001996) (lf 58830449360938) (lf 58830449360938)) (node (lf 918836587893719098) (lf 8781442906086034505770) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 4630683653) (lf 1035951068658057312) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1116991671688036404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480331) (lf 134700106727444) (lf 15906480331) (lf 15906480331)) (node (lf 135255903944894) (lf 6272613642368306118676) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 16107044918) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 8781280757807751200776) (lf 1777753) (lf 1777753)) (node (lf 3342661) (lf 7969786155846221561878) (lf 3342661) (lf 3342661))) (node (node (lf 954862087049461892) (lf 1116978477548355612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 1116998268758081600) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331)) (node (lf 810742500255236140) (lf 999887085186564128) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8855419056655101018196) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194319) (lf 792710503452590092) (lf 16175194319) (lf 16175194319)) (node (lf 1026926277485690944) (lf 972886383511928902) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 581639) (lf 131950724382826) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 12080463924) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695947) (lf 1103490771094913056) (lf 1695947) (lf 1695947)) (node (lf 3260685) (lf 828755799856988180) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 131948912115736) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 981886979388538938) (lf 62125695672337) (lf 62125695672337)) (node (lf 16644776148) (lf 6272568599774962565128) (lf 16644776148) (lf 16644776148)) (node (lf 3309929) (lf 855771894291628058) (lf 3309929) (lf 3309929))) (node (node (lf 48930482233367) (lf 1116978477548503068) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1117009263874179144) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 882806691161735176) (lf 61029942616135) (lf 61029942616135)) (node (lf 94567328989228) (lf 792723701350400036) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 864779649745649808) (lf 112161729380396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 954875284410613892) (lf 126458870415456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974947) (lf 720652913172807692) (lf 974947) (lf 974947)) (node (lf 125351037042699) (lf 999906876395864132) (lf 125351037042699) (lf 125351037042699))))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 954862082686631988) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9150666047623862812768) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 7969786150348663422988) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 954857684640038936) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 105560230330422) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069697327248) (lf 134703731900490) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3244315) (lf 7453376399873705295892) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 119853881704472) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 981890277923422272) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 999873890375385096) (lf 123710025195679) (lf 123710025195679)) (node (lf 1138712) (lf 7305649331493499338784) (lf 1138712) (lf 1138712))) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738289045536) (lf 1117018059967332424) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454243913) (lf 972852293282758664) (lf 62129454243913) (lf 62129454243913)) (node (lf 112159514787894) (lf 882796793409601574) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 864790091615698996) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 134702523547656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708437688) (lf 738671705165348884) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7526974222789667537028) (lf 98963160465432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 1026932871938015286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 396363501956268052) (lf 630578716367486984) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3195179) (lf 7305631311597431685142) (lf 3195179) (lf 3195179))) (node (node (lf 83418980732527781374738436) (lf 9150359765465805717532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740197) (lf 12885770304) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272225) (lf 7453223270889304653832) (lf 15101272225) (lf 15101272225)) (node (lf 85771235688476) (lf 101165808025632) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 6375858207) (lf 918828887084285996) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 666609717644263436) (lf 15906676941) (lf 15906676941)) (node (lf 1008908580441292858) (lf 7453340383171314171946) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 11074084997) (lf 1080987064931844192) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 9150503893848021368884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480325) (lf 1103478675661520916) (lf 15906480325) (lf 15906480325)) (node (lf 3252619) (lf 7231844334202947633172) (lf 3252619) (lf 3252619))) (node (node (lf 1433745) (lf 1026926274868150296) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 1080983764853276726) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 6493920521460625080328) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260743) (lf 101165136936982) (lf 3260743) (lf 3260743))) (node (node (lf 84022336846697872777953286) (lf 105563585773596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261812) (lf 981896874993221704) (lf 136352328261812) (lf 136352328261812)) (node (lf 57181383442468) (lf 7010528434717234380808) (lf 57181383442468) (lf 57181383442468)) (node (lf 94562832187399) (lf 6494019616045590200356) (lf 94562832187399) (lf 94562832187399))) (node (node (lf 87045020344130017658339344) (lf 8855301941074556616748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021381) (lf 9150593983432754987092) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080995317645164718) (lf 891789696731136012) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1116998269764829248) (lf 972888582535184458) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1630343) (lf 85765531074584) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 981883681927544884) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1103500666968145956) (lf 13893198023) (lf 13893198023)) (node (lf 3244303) (lf 765693307493105684) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 1026932871938015256) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 102261695512634) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 7231799291609604079624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342703) (lf 972865486348091418) (lf 3342703) (lf 3342703))) (node (node (lf 48929945329673) (lf 9150503880653881835548) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211743) (lf 15435874376) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231)) (node (lf 837768496066019380) (lf 7969876235535350530084) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 1008911880453079184) (lf 9150539918246993887276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276964839556) (lf 136354743648356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059)) (node (lf 136348502523976) (lf 999907975907491910) (lf 136348502523976) (lf 136348502523976))))) (node (node (node (node (lf 1138821) (lf 1035944471588290644) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 98963160481844) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1117018059967381604) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 882782499758440460) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 1026915279751708696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 116553870278710) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1103490773510832196) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 909808495569223700) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 1080987063388209176) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1080969471201968192) (lf 3959873587) (lf 3959873587)) (node (lf 14967070879) (lf 6493974564656153624584) (lf 14967070879) (lf 14967070879)) (node (lf 125353654517784) (lf 7305658338692754096160) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 10537304204) (lf 9150611967044938924060) (lf 10537304204) (lf 10537304204)) (node (lf 106115691323553) (lf 131948912394312) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 5903624713299868942348) (lf 66527500738633) (lf 66527500738633)) (node (lf 119856096297014) (lf 8781559997477323096102) (lf 119856096297014) (lf 119856096297014)))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 954862082686779444) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 1103500665089097736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577847519) (lf 855765297221812244) (lf 16577847519) (lf 16577847519))) (node (node (lf 253969) (lf 4832280600) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1026937269984591926) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 6272523563778688778248) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211569) (lf 720658410730946582) (lf 3211569) (lf 3211569))) (node (node (lf 117110136283283) (lf 8486313007608072929308) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319140) (lf 9150566950839874437184) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7181475939) (lf 8781388844198808289288) (lf 7181475939) (lf 7181475939)) (node (lf 981870490002604060) (lf 8191237162221244547104) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 12819095703) (lf 1026915279751790636) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 119860995244116) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (node (lf 1080966174479351866) (lf 7305793455477668479024) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 13221601413) (lf 1035953267681312868) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 8486457135990288580660) (lf 11879637129) (lf 11879637129)) (node (lf 1062962225558880396) (lf 134700107366420) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211529) (lf 720657311219318804) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 112155286896664) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1117018059967332406) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 7453151213295266594824) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195211) (lf 8191237156723686408214) (lf 3195211) (lf 3195211))) (node (node (lf 86871553228934) (lf 9150449837458353291292) (lf 86871553228934) (lf 86871553228934)) (node (lf 34088820293674) (lf 1117004865827602504) (lf 34088820293674) (lf 34088820293674)) (node (lf 130307497435301) (lf 765686710423339016) (lf 130307497435301) (lf 130307497435301)) (node (lf 954857688331354156) (lf 7453250307880231714852) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 87046201075363972785569808) (lf 11543314476) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 9150621005030519259220) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129789796400) (lf 6051252709085342334988) (lf 62129789796400) (lf 62129789796400)) (node (lf 116553870278663) (lf 118759604682840) (lf 116553870278663) (lf 116553870278663)))) (node (node (node (lf 9740205138888510980100) (lf 954848888546885656) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 9150593965840568942644) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 1103490771497566246) (lf 16040714439) (lf 16040714439)) (node (lf 3178773) (lf 792714905257377812) (lf 3178773) (lf 3178773))) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 9150539925943575281722) (lf 16174686383) (lf 16174686383)) (node (lf 50033282596890) (lf 8191029983444245594120) (lf 50033282596890) (lf 50033282596890)) (node (lf 136348770959367) (lf 101166075904026) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 50031738707987) (lf 954848890023739420) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 1008926169741606984) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351)) (node (lf 954862086377865268) (lf 7453250308979743342630) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 2885984291) (lf 131952938975276) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 16643981418) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267)) (lf 13691347020)))) (node (node (node (node (lf 1138823) (lf 14630871130) (lf 1138823) (lf 1138823)) (node (lf 12148056227) (lf 8412553066105004310580) (lf 12148056227) (lf 12148056227)) (node (lf 50032947060803) (lf 1117024657037197418) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023655) (lf 6272568606372032331796) (lf 2023655) (lf 2023655))) (node (node (lf 86321394720901) (lf 98960878764056) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741830492172) (lf 125351037042742) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569923) (lf 1103512763743715396) (lf 14698569923) (lf 14698569923)) (node (lf 3227941) (lf 720658405899059222) (lf 3227941) (lf 3227941))) (node (node (lf 1220629) (lf 1117019159478976536) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 116561118134336) (lf 12550824099) (lf 12550824099)) (node (lf 6510329944) (lf 7453205256490795139080) (lf 6510329944) (lf 6510329944)) (node (lf 131950724382744) (lf 7305703374689027883040) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 2214846487) (lf 810742495758942252) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 8486457149184428113996) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459)) (node (lf 136348770959414) (lf 7305703380186586021930) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1409392645) (lf 119856096428122) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 1026919677798449204) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167988748) (lf 134702523580428) (lf 5167988748) (lf 5167988748)) (node (lf 16510730462) (lf 972858889278275604) (lf 16510730462) (lf 16510730462))) (node (node (lf 385031) (lf 131948911968280) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 15033172022) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109332) (lf 7453115184498247565320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3309887) (lf 828753600967917590) (lf 3309887) (lf 3309887))) (node (node (lf 117110136283269) (lf 85766739247132) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 9150593972437638709312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779)) (node (lf 1035913685531148316) (lf 891800694129475616) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 35736342749209) (lf 9150422824656682041388) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 14227947604) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 720652908340920332) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954868683447631936) (lf 891820490707484740) (lf 954868683447631936) (lf 954868683447631936)))) (node (node (node (lf 1105927) (lf 1117018060974129252) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 119858847760436) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 134703328296986) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 6272640663966070390804) (lf 3326217) (lf 3326217))) (node (node (lf 1433759) (lf 123151745351704) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 675614712641273864) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211615) (lf 891795196571336726) (lf 3211615) (lf 3211615))) (node (node (lf 18143619768341) (lf 981870486714122268) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454634) (lf 1026937269984591944) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074083391570215076) (lf 7969786148149640167432) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1026915279751708683) (lf 828759099465662500) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 106113677893777) (lf 1035922479140896812) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 14630600794) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192107185) (lf 7231844329804901122060) (lf 132507192107185) (lf 132507192107185)) (node (lf 119856096297032) (lf 8191246189211708604484) (lf 119856096297032) (lf 119856096297032)))) (node (node (node (lf 1138699) (lf 1035913683047514136) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1116991671688314932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079631) (lf 1103490771766001706) (lf 16175079631) (lf 16175079631)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 14630469656) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 981886980462428218) (lf 16174686381) (lf 16174686381)) (node (lf 122060489244874) (lf 747672307484540936) (lf 122060489244874) (lf 122060489244874)) (node (lf 98965375057944) (lf 101166478606362) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 1117012562409111624) (lf 12819325103) (lf 12819325103)) (node (lf 1071983720075411622) (lf 882780300735184904) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026919680415924276) (lf 882806693175001126) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 12013838499) (lf 1008900881645305900) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 8855464095949909688410) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 7231889365801174908940) (lf 2023635) (lf 2023635)) (lf 1026932871938015243))))))
set_option maxRecDepth 524288 in
private def p29542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3e045828e850f022c143428981160a22145c08b05150a36045828c897f183c25f40af811202ba056c089015902ce04480b282b301ac0ac45598c1a15622b0c60d0ac11576306855c8abf18342af44c58c1e1312260c60f098112f630784bc8987183c26143398c220ce219fc611067d0cde30883368c63182c318440180de1002201c06f080544c630e862c840318441005031876640c2897c0510db93fde0368ff6a25b0b7c86546ad8d5a09f2895c5af0c6944a60b881d0a24f06c483fc06b20fd4496041810d030205e2891c11502b701ac0ad50b781e242da890c4530c69447e31a85af068e08ea0abc06b02ad394e7298183030236a2729cde3030a394a35bc2bd01e60e1c175415d80d606c40ae46af8d6e1aba86cc1a700ca0d0486c50298a5a40a233fc6f30cfe43c2835c52f09211afe29681ea880b01bc20246bd820a07ba352c6e10d7d0dde16381a706a641ac1bb86a50de21af236cc6c10db11a2e379868aa07b41ac13a903ca23b020407682990082025a0abc1b102ad446e0d880e4a01b022c806501b80a2406a121c065048519c602586dc818f19c406351198096406a88bc10708d2039288ac107222711ac072492d925a026a17ac2f501c9444617b80e4a21f0e1c0e7510d81f60662885c6c90ca9442634686ca8cdb031c36b866ca20f041c0725095a12a031a882c2c120d5440e08391008daf1bd436b510181160b340724433811a10ca335c061018e19ac379865500ee00148374437811a10da87fc06d059e039287ec1a7010643f2354c3410d5143f60878341212d43ee078845b0c9d43e607884610ad6193a87bc48501c943d628d848a8ceb19d406350f3818e19ac379865500ed43c6030816502a1193e20880610c9d43be1aa85f2a1db19ac063506fa0de090a817c059205d43a603090e8a1d7196435c407b80c201ea874c03b00e5439e0b280ef05761aa2872c061211d4276030803d082e01d283ec38705dd1aa6030909d0dc21aa4120800d000a41f284ec0610cba1a1c84e5095a12a091a843c013018e421c32546b38dc21aca871c11521bd43860718490a1bf01ac0dc81588d8b1bc436250dd822a4322369c6c10da524b649680c6a1b719b4063508986a6031c8448178a1b3043c0a7427b86a609ea86bc08504f519a635986e10cd123e647c88af14b2049c49c48f991f20494095897691f323e40968880a1ab125c869c4d3095919ce33980c6a0770c4c19446ad8d5a40ec17550d186260d6a867c1e3073d43362c48626a0cb03dc83246798cf21bd432b50cb88da0392366c0f50d99432603581b702ad431e1898326a18b1bc435250c38d3219663788658a18306040e750b780ca42da84bc063018e425c0aa50bf8d6a0bba85ec1050a5e07ba5f8c56f17e142ee35786b705d942e602686dca16f00e403946638dea198a834d06905d942a6042806503f242a413e86a3216b1bd43575095a12a1a92859c1e3074142c603290a8a12706740c180c7013224b633586f30cc11b36044804b01591a864968937042e2642328c04b009a065a324c6a10d52192432886550da2424a337c66f018d193e063866b0cde192432786550d9a424e8498076a15f031c1fa866f215b1bc436650ab8d521b8436850a983f2090a853c1b7214b01ac0ae50a3831e079a850c3a907f5427e072802702b142760398003029d426e04b82eb0cc61ade37a86b6a133023423380e48d071bc434150978d064256378866e8d77194435d5093800e0fd2832c089031e4192848c6f30cfd420e0319082a11f01cc833c0c720ce1952348c6eb0d2140f681e82eaa0f341e4350508d834a053a845c6f30d411a3637a868c8d931bcc36450898d1a421e37a866ca10b1a540e85083821e4206063866f0c9e1a0c0a8507f822a055a342c6850dd61a9a83ec14f00e641ee33f90798de6195283bc69720eb1bd433c506d811641b2839c6510d5141c629b85a0a0df1aa406386510ce541b616b828aa0d707e41205069818e1ad4833c6f30cd5419602980aca0c712ec0a342078b861902102c205040e1822830c61b0c5f182c1a6862ea0bf05cc0c4505d820a07b282dc60b0c5d41660ff8032a0af072c1c55055838e0e2a829c61b0c8118b6305862ca0a30d841b1831f05110be618582f901c9413e05181e10329072617481c90721124e16a8288891312240688492a09b006401783e6a0970d841b29049811607f416b8288a08f0de41b0502187664082822c08d08de0ecc21b50438c220d1c19b5041822a050281fc2ed207b1a8481dc6f30d6940e606680d10a3140de06880e103d10ff603783fca06b1b3c819c6eb0d09080618c833683ff07fc1008608a06301bc23783fca05f0cd40a0502d88f20392815c119094540a623581b50a311b7607e807d80d201f20f8c6f30db907ae0f880cd03d5409e305861b0c614096296902388d61242810c08d08de10ba80fc6110462158280cc08d075a40621ffc46900de0eac1ff501d80d211a41ff4e8787660eac743501b80d2040403e5019888a119c217501788d20ff280ac239044e00ca809c61720231364314500f884213c2806c2d90515402e21085a4a01317e4803c5b30c69401621084f6a00715e47fb50018c2e18a27ffc49b093a00ca7fec6290bd60c9a7fdc2e50bb53fe618b836906ad3fde10182d5049d) (ReplayFast.packedGroup 6 0x3ebe013801702853b1613a84211d8a3eba7bbc27508423d5a762cec506823dda939c53704ea10842d35271892e1334937c12b095949b604481949deb02240458dc11de60a5477a525f893213f28ddc5ad056138c6044808b1b8a3b8c0c38e309dcf00dc726c45b237538de11482b29bbb022471b925f1c9a06146ee4e379c6e3b9a935c6110c6949a63c884cb0f31499e1b4838aa4cb009c0698158a4c7132c8005261892e12b271bce37030e372a92fc1810306368a92ec1851bc9496e13a8356a4b308241058608a4af18241058364a4ab021415c8672a4a7021c22e86e8a4a30b1c0d7866ea49f03b40798cb0a49b03e415080b0a497040c924c1b301c9491e27c9018a48b040c0da80e4a48712ec29784e2a48311dc201404f809e01f25c9c5970b262e4a91fc58d0b2216245c6523d892e13ca91dc5930aa548e629b85508ffb3fdc13347e5a44e0d923e9c7e50fa60f243fe47e587960f143f2523785ca0e2291acdab02d2364a919d1b707f148c614990d6a45f167c85d522d89de109a914c295245148ae02c8146a453025c33490d682f306940878178a293011c8a4522781160b5c0724679882a12a433c8074a44b042c0878d948cf319e4097522388a602c42d6848ea103018c840522183ee0a5c86b46af85720bac35790d6a43f118c2b383f487df11bc1f7521d812a110a90dc2a9243303e405852178156066290ad1790741484e29a854ea4230d2c19c520f869a409a0a5c229066d05160a58019028948363018558a417137c90243ef876610121f2c3e5003a0fba904c0fb0161481e18883268abf18142af5205893212fa901c31906c9480624c84c2a3ff02ac0cb51fd860e17928fdc4cb0c5147e6118833ea3ef0f742af51f583c60e728f9c30f065147c62a18032a3df0c1c1d051ed895a47ae2f48628a3d3072c29351e78276130a8f2c5430a8200ca8f1c49909fd47862ff84fea3bf19148e3c5c90b8e471a8eec5c901c907860f081db01c9476e09e833ca3b30b9414e51d784620cda8eac3670715474e2c98624a3a3021c04291c4a39f184c31451cd85f60e6a8e5c63b06c1472623591c7890e03928e2c5370b4d470e24b84f6a383019436890ad20e619bc0048242a37f021c22f86e8a37b015c05751bb875210448dcc3f5236f442c03b51b5836a0414889503580c61bcc81a8154a367061c04b51b1807a03c420b8076a35f00f420583f5221601d28d6d1ad1a3e03a46f151ad81de03ac65f51ab809602ba8d4c2d30bc2469e23685cea34b16cc22b516d812e45b40e851a383560d040a750bb852607dc85d51a181c612328cfc3310761467600c815aa33717d431a519989da1462832d065031e014c15482a722ea465e3078634a2e306a48b843b7876e0ed43045089810a0b0c8445079a0f2090a86cc34121b21a14120519587620f9a89ec2a92279464e2e3863ea32306cc1c1518f8a5a07ba88dc06b2235463606f81e6a31717841865189806e01ca8c3c2c50cdd4616071848aa307178c31a518183760e0a8bfc5ab0c6945f61a981a702f145ee2d682b2a2f30b440dd9114a2ef06ec81651758286052c08b8336a2e70e941f9517188c241ba896c1b700d644b28b7c02f07f945b63318696a2d70ec41f5502d85be40b28b4c4750805459e33d8664a2cb430c0e851638756458623a83fca2bf1a0c0a8515d88d245528adc0cf019a0e0a8acc4690915455e18b8358a2ab0eac1fe51538aae18d28a8c03107d1453e3058634a07f0aec2b485d3207e090a842c6e9210945362a5821aa29700b411d5149895204ba8a0d1410705451e1a88382a28b14ac31641ff83fe08ea8a1c6110c160d3a8a0c2df0c7d44fe0718382a27b114c058513b834a043c0a8513988ee039285dc2b9217609f289bc65900e544d607d8451016144ce1d583eaa22f03ec05646ef80e6195484886ee8d5b021414981f70d590ec61d883af0c1143f61558634a13703b40208299213543ee082848aa1f30f1425550f182ca4232876c247215742ac1fa503d80ca40f2356c2b90d59426e040909a925b0204496506f80ca41ba84ac0652129424e0759092a1cf013403e50a9810e43ea850c2bb21f11926033864886ef01941bb427b810a09ea83ec2bd20f91bd616390fc8de7117485046f180de445a377c19f21e11bb60cf90e68dd70b04854407780c201da039c06100e501e6030807880eb018403a4179810605e2120c0650481026e040809a84fb021413e417b810605ea0bec08302f90fde03383f687eb019c1fa40978102025a1f9c06707e50fee03383fa87f3019c1fc424580ca0912124c0650491091e032824682ab018c0aa415180c605420a9c06302a5053e031814e884f021c2134429810e10a204cc08101310276040809c84ff021413f464d8de21932372c6f10dc91a7e378869e8cf71bc433d46e98de643b236ac6f30da91b0636086ee8dcf1b0437446e38d821b8a363c6c10d8d1b8637086ec8d871b84373469b8dd61a6a325c6f50c951a7637a86c28ca71bd434e40138ca6004a326c64d0025192e3258012a20b0194882508d821e018c8465125833a4492249c08b0925405e0379016a04b0414812442f811a10ba05ac089016902c604480b08ab718342ad433b8c220cea19ec6110679400e0369002886302342184435811a10d2127c06d049d)) (q (ReplayFast.packedGroup 6 0xae49145079834a043c0aa4fa980c606b43394fa7877618227d0c0cb01920eb402d80329f3b0b3c1508f9b84060a22375c1ab02a90b9e043859f03f241bc12186eb0d560b9c36085be9f3311cc1dd84309ee7185c5634f5d9eba3dcc43e812b12e53dce092812d11e93d764558935024e29527a9c06b213d3d3e04a818c9e97186c3164f038b863c0630f863e9dff185431244af879212bc2f685509dfb0f2477cc5370a993bde2f484ac9deb164c2a78ef38bce189a762c1b3244d3b0e2f684a70aa13a8e0ca819300a602c2750c53f0ab139ce2c58e698a6a153272fc31d026e0cf2719c5b90a7616826ffc5b301560ac26fdcd3d1efe102c7c0481f9eea3e0c2cf8f8a8f571eac04847f18112022c2d8823705651eae044808b05f61e6611482ac8f2b08a419f4739a0f201da14dc5010a4502463d580910eb21e3c39a876d053605cc719808b1dfd0a6e723881e81231e5418b80910eda023404587390ed61fc470f8843053620343cc8868853721a43b582751c3e210c307808924b60d6c1b381730e8a065c31a839b027a16bc170878710c2085c14d47f18fe2213606b80c9092120e630c853b0be51fc604887391072215440e884d0fe1081e30f82069b67184c1b38640909b13242d5884d011a022425583bf08ad21360468495092e13f4421483981221ce43b5879501ae0324247886904ea0c5c3b68839109a0b8414d484d87360d9c1ab4839812221a4048880d103a1dac3b680890056005c0458275107247f42d485e310c20fb41e58f9d053237fa41cc0890116178441c82991bf520e60458f98905b0d9c92d48198c3214d42f94811811a13ea3fdc61d20b51ce63b683738c36416a048c7950eb20244932876d06e61fec39c8317011220440b9835b1b923a8c14a829706b23c0c77b834104a23bea408c7fb1c3e207a39cce1f0e721cdc8cb86170eda023404588110e621e643a04811890216bc3a1873d0b26189a3fdc75901221db41b987350ff609d418b8089004e005c045835b1bf606140a18e668ff7206430b862909a61c6a3cbc3cb0a990dce1b987968f3309d42108fa88f2f1e3c408871309a640043cc470b8b5218d21b9c78f011a0224045860f1c3e20e40cb813d06e6213413a8fa9084244ac3fd43738efa005c0458029108a08ec10b8f5104ea2132048c09106e61c2c3cb90130df51e5e0448197023e04f4809903b0dfd1c2e1b9851b24c61c2a1b9c51b0e520dcc93487910e0202243cb81bd03291e5e2908501011a02240cb84fb023e49dc3cb43738112065c09e8db281231e54932876d01221d621b8c5190c890246046808900fe022c809882d062e09d492d8eff1d8637ec7d4837306e202440c1908308ba148a3c4c2310ab51dde7258e35030636823b6c34d106e1ddc3c4876d0eb1382e09583289c13023424a849709fa1d6a3b6c2fb1bd2022404582b1055a16c4107876d068e431c3c2476d841e1db26fec5931bf3185c313476d868e37e430b90c70ed937e6313859310491e263bb834d106e022404587890e96185c6f487b70c4e164c17d87b31beb08b41564de98112022c18091ba9b8f0c4409283289b870c441944c4d8112065a3bbc7770f551e3e044927c8eef0d3441b92650112022c1a3877724da0e641ca878f1b6631347504db38eda389481d4c4d868e49b41cc83950f1e0354046808900fe022c0148c4d1b8636cc6e382991b720d046fa4dc79d820d047b94db3849e09646d94dc38112022c7cd82991bf936ce2b181a706e2370c7018db91bf2381c65b8063215203c470085791c12174c6d94dc38ac60a640208ec11a963e947d0806301d239347cf85791f4e46fc6d986550b3201da6d9c45f0b821b843394c4d868e49b41cc83950f1e0e1406a808d0112022c0148c4d1ea63d2c75c8de91eae3d3c0d38371049e096403180ed1eb6158c69490a91eaa15e47ae85d3237e42fa626cc4d218e404c37f4c4d8522005c014823b0c1a094c93681e3072a0224013911f032e1fec0a38e1f1d891e3e0448275189a0d4c705878e989b09d46e3878fa18e1e0a3bbc347052249940448027002e00a40a0928707320e5439a877704ea1e3c6268dc31b8e1ccc77a860f04a6447c6d98095100931360138017028202240b983531cbe368c14a8e728f1f09d43cd4777872a0e64013801702820a44044808b00521ddc3b68701024a31346ce8e65012a0a643c7911f1cb11dde0138017028202240458ea102e64a1472f8d9d05321dda72fc7331c3e1c44092877a8eef1ddc7348e590682094c72f4ea19b8a3a8477e8f0106820a6477c82531de54a1e39a8347004e005c0a08e311c6709d44164dcb9c86060c6cc4dc38112365414a82971c66096c7174db39b66370c1a08dcaa50b02240458df9030a3992705c2970526382a6e3c089052e0a4c6e352838a6e153a940c2751c61391e046850d09f538c60458e312502060c0c28e46a50338c4044808b1b3a06046ec527f8112022c0b980951dea371c1498dc4a4fb078c0ca4ec5811a022c3cc88391d8a213293dc4cb23d91c2e38587912026204293cc4210b413d2e7a98eb906823d2a93bc4cd24c13896044811f032d387e046925e8eef387c93a83951c491cce39987770dfe04b43854777824e04943bb47338df61c9c0958732a4eb386c6c981831c39387e70f83531c35) (ReplayFast.packedGroup 6 0x361c037806905ce209e65e87d3998a18d2173c1a301d6010c31a80db00de01a401187d30bc616b42ee92af1ab60a246c48d8105763544232856905cd1f4e06e80db019601bc034805f0046123421c85b3088e0a246c08d5108ba0b044968295052e356c12d8d2c822335f43f9806f00da33bc3e984df022215ac41388350afe16642ee882e82231c5411e8cef0222331606e80cb08a63f2424641118e2a01a40888cc48fa73fb438a8cef00d234d466984090fa6114c0888caa9a6b35f40108015028e0d2c27347d381ba032c24685a90fa533be38a8635047b01a401080150c22183c0a38c2282233fb438a80691afe03ac04081131fda1c543f981a310ae1184034805f074a010c677825b1ac60aec33a81110da608f2677c04301d611840d180dd01b6032c036806900be008c61c82671a6a460c31a848d087216cc1448d5705820a5c496485780d601a4677840919f11fce38a8fed00de01b40348d411a7e10246a347159d0a1c5420b87f300de215a7dfc3410dd93b7e0b2916500e53b4e32a80729d0b1c5420b87f31afa01bc0358edf0e324a4c79f471d8532026a38cc52f25391c567f687f30e2a4a740378c970c691c560378fed0fe63efc6be8e8500d63b4c01080150a5e3cc40b292d10e2a1c8426f92988e2b16442cc85970e321c7438a85a91d414b467f687f300de3f823f9cd7d0fe614bc386841108163fb496881651e711fce208840b1fda1fcc74652d382ca3b623f9c7f3253d4b460358ed8a59f33242088e2a847b0fec006823d212d4b160fa8240a10309d47fc4fed9fbe204a6becd7d258a3b6e6be806f00d63fb476d84191dbd3fb66be806f0e1a05a47f64d8f81e20aec37490810caa000c0394d7d80de01a46be8d83186e363c20492bd1af535f66be8fdf102635f2966c40d082635e2965ccd9081a337274cc411081e3a62964c82f0b3220d2794cf291fba10647f04f29882a3ca2961c8211942105464b4821881610442078fe48227044c41092c525854b1e0fc906ea4430b0491052c58816103c962857119354b162078411081618d47ef8fe4a587044c410806f25863fb66508fed082e4af47ee50b1858242c2961c821083210540378fe119464af631a8fdf81ba032c22792b90919208608980dd019601bc0348821091a3f7c95e840d082635e495c806900de30cc31a52bd9fbe4af42b880cb01ba123495c8634a57b01bc03492b79b0e101c6bf4fdf819603742468069186e01bc6c186351b1e4ae42048d7a9f9300549048f378b5a18d2410c11300de01a44108f371ee3360c6bd84091b1d3cde4108d7d80de01a46be8d790826361a76bc3831ae935f60348407081a35fa410c44f102715c431a458382ce067c0ea4571804a0054307860d07d5044e410858300de01a401280150ae214a46c28d910812044c6be47f380420054308860f028d1f4e3e987f3078e204a2b8c8210ae2105c205806f0a523fba2b8c8210ae2160c2948ed69dbb009400a83eb0b5e0f9a76bc025002a3b5c089852f1e6d044e25d81129daf3b5c037806b0042005407792bd1fbe3f2476e84bb033e051c0a1833502fe4adc7b852bd88224af425d8fe6a57b3f9c012801502270fac1f385af02254ade8b290e89daf009400a8ed709760fac1f392a78c1a44aa76bc06b0a5214bc76b81651e6d424e6b884091acd3ca620b8fec90cb17ac19448218ae220822c1c5830ae201a40378cd51d2603740658e9508323a44294929710a612442c88847a52a211a2c1c583081610442078f291d323a6c294929e8b0701a466d8583252e4a9c2748cd88b0701a40358cc90a5a33342c1852919b1160e0b3870c8ae3146c94b92bd0b064a5c2748069186e4a7a2b6c53f0ab5044e010801524d6051a088c2bb00be436c946864b0ae215b408881130be5217e0419092902f0b1c35445838b0601bc40b885f0832105c4328ca1253d219694b806f256e325c94f485f80de4a7442bcca30c69205e94b840b0822103c40b84e91fc9205e20784110b064a5c95b8ca7253d160e2c1840b1e524a7a2c1d29701ba032c0378e950922122c20c84171d223a1440b92950b05205e2c5859110be0f74275458390ca165c42b83dd24f6205a2bfc5830bfa15fa794c025002a183c30683eb18a53b2e76581651e514b068c1826aa2cf061c8b34dcf9b9e3bac0c28de09b9f061c0c08dcea57f01bc0358eaf02c2394295ec4d510694aee0fa928ca573009400a85ab0b520fa295bc4bb09d54a5630f9294a55f037401292aea56b0ea42135083834a420a959d2b3199a32ac0c18ccaa5674acc658818519f54ace0c38181195d4ac610b85528027004c36983faa2cf02648b3812ea55f16ac21851b9802200148dc52ad8b521562955c5b10c694aa609584b2a35f0e948d74f119d7a34c40b28f10a54f1c3441084d70fb54a966b6816719d54a8e0af8ceaa5434a840b2816b1c454a8672581611d554a7e31a929d81ba032c24885ab09154a6e2238634a5330d2c0a345258396149294bc0cb0c160374248917f09154a56037806d0b86160a949c1650e194a461bc839e8abf16c411b855f066d4a3e29f8580a51b0aec83746498c92090a945c6030c0e0832944c3a5080e0fca943c1f5250b0b241215269803a009401580311ffe1302914c4770809447e07080d103dd42fe277817ca13f))) (q (q (ReplayFast.packedGroup 6 0x4b42564c0b8bde0ca25e5d1c50b4e2f2c4c485ef252530166028c0d18163bd41078992a52704b419452858992132c5c7525d879248e292ac22d056949460e288cea49f165477e524b85b2179291fc60d0c69312609681c71891080e10182d5051d488e32286430c3e3b7a90bc61b0c85484e0e38b48a3a313242658b74a373132446d499385fa0ad24b2c60d0c16264c4b28597133529ce53991c514e9295652a91c514b146ce25691ab8be20ca21adc5a70bde14dc1ad8a1ea347132c26688b2a2db071c293516781d645b2844c1a72111044e2c48112a13f03b484f4e73878e39ca8b2c06524a144a60779128a06b06b481a50d9858e436289ec10121cd3ca630283609ba702246e94835821a20d238ec0410e3934fe0328d3e9043208479450bf835242fa0aac1ad02a944de07d9222972716245c9512b85a2492a85bc03f236509ee161827aa0fb03cc83e46f380ce1bca677c03f19dd428e078924ea127161c909485d868e47e242cc0fb2279200e18c835e8f4b1e9440180b0900f10cc21883b909f1200e00d801d0512038c21847ff8c7e17fc27c47c58bda13da3ddc46708611ec627c860706c91e9606780d1051200c4218477988f20b6407247658a76169a3afc031049d1d56300835e853f1de414f8087010210fa14fc0870102021414f85b10b5216bc40188070eaa169471985a70b6e20a42f7861f0c820a741b382e50f76496c3d2429f853e020404287ff0b6616ac3af885d10b20a7417287c50106021c04285a51c66169c2db88290bde187c320835b06f21ec214fc29f0eca16cc849429f810a020410b829e8ecb47443b25093a3a2200a3d2c3790f4940b630e862e9fdb059440b4fd181e219227e4c31906c13cae1d283f69e2f03ec0594eef85261ada76fc47305b2173a324d1b90c913b767e88fdb0b3e3eb276dc3cb2471208e411925d1ddd3a162ca858f0b32304a5d8cbd707962ec270cc5870b2a164c5ca4de1971e48fc5c44dd380d203d48164d8781ea46aa6bec49909f1358e30483b119e7151c019485789961892249c2030925203e0d880f721451fd60fd824e8e33020c08781a5210d044e30a8626822315bc9424015822200540898411081601ac7f68ed8822701ac0348111002a309408986348ae313bc67941139fbe215a088c111101e15c43fa8111002a1c340af811309d201a430587191afa102468d4813892e12aa2b8c7f50222358c38681611ba6361c2b88d7d10264ae49644dd38ae23b7431a4d8789be4a5a6bec0690e3234926b1c11102be1c326abc6a30485334e0798d628d67435c3599254925b128c3044823830e06046e947f582221fd4407c1610e191fd6088892d00d230dc088811f19a635ec262880f078a0f243fa912b1045334e0348c37257933160cf8c6782160542630c1ad02a1005600a8eda904f111480c83c1a40a0f9a00ac3c10ae21c6400a43c1802a209c03783c10e323ca23e9c2e507211c6638c86348df316c41f443c180de15c4651805f882e325a00ac827022201bc37c8f2b18c23c7c00a806f18ce1f4a00ac06f00d63abc085806d1e2e047c95f803900be009400a8de1010203a46628cd30cca026421c825b1e1e43a40fa86570c9641d41e0812f1e6212941f34cd380de3784074811f257e35f2662c06f1b9d3186088806f0df2209c6308dcf0222209c37c806f18c205fc0358eaf0216047c95f806d1e2e42dc32a90912346197435d82bb01e2032c00a80ad05220e2c1754c6180de01ac757810b023e4afc0368f17216e195c83a866301e200e409784a518c23cc420b8f3e98c301bc012801507ce10e422880991bc1316e25284e28e77067c0778ede8df31cec0cf806b00de316c413811102d6047c31a8c61198a066437c473b904e04440b580ef007203740658cd309164a7421c8d570e7618d26bec039226d1cee08f806f00d618342b88c5b192e31040cc810b030e459c1e4873a9aaf0374065929d091601bc22886350c1e182c64b841509c23282669c827022205ac077803919a634d689b869899a7146c413811102d603bc0e88c6180de04444138c61030e334c7ef8e15082e3862669c06f188218d2630c18100de31843e9482780de01a4088806b186633c40858cd31a3a057c0cf81510d061a6469a8d5701d6209a6abc51b00d201bc0358cf1033e057c61981d1030e209a69ac06900de01ac678811119a634740cf810b02be054434386bb0d0201a40378d1d01ba032c24584910ba234d46ab803f008e32f42288d789aaf10e4331806900de01ac678810b00da350402f8cef197a11446bc84491aae36046a883a71a7d355e0658015015a0a44036806f00d235041508d5b057603cc1764cef830e33ba69ac4390cc601a4037806b19e23474085806d1a82047c06d805f004605fc90b8d35197a11442248d791b02011c1d38d3f0512354269fc08503f2192a69ac03f19df03ac04c4cd380de01a4619929f00d201bc669852f1b05334e034806f00d633c4496c1630e1920d601f8185025d20be33d868e8fe717fc25f4715807e03ac8b342e78c06130a11ec3dd241a130a088c715022208f494f41118e2a3fb46be806f00d20444089852f1a39044e03481130a5e346a089c069081214bc69241118e2a3fb403780690222424c6b441118fe61c547f6811300de01a411e81111af2) (ReplayFast.packedGroup 6 0x294c8d184d5146d294e51e84cf14a547469b791d126e62f0a9b7cbb925be2faa06dc0db26dd4e4607183fd0afd4e3e014931c8fb700543ed538da54e4d4a9c5c61b06f24d5482984790a324d0e0699342a71308c419e5387942218a29c2c53b0b72168a9c1ca7726bb4d743144a118c2e28429c0ca3909ae2292977d2ef0779036e06d8288a6ff29849bec4d911494dee9b2836126f306cc0c9537786c20d8c045936aa6eb022c1b1537389b2135446d53718192034c0f7926ca6df4dac98e536d9202136c5b5536b863e0c84019536386c60d84045860126c54da65fd9354a6cf0de41ce53658326065c07b81ee96032c0422b536386f241449b0c36326bf0b64320535d8c2e2afa9adc4790c814d660718518a6af04bc83b81d0a6ab0de43215353a47e12229a8c4d723d14d3e0ef839ea69b131c2625341892a17c49a0534b8bfe12d43165349884210f291fc5a9247d4d1e2c0857d268b11dc1fe534381be06ec8285341932a130a750c5af07ba3a82562c217240e2b1299fc5b70bb14cf604a92d0a67716dc2eb533385ca4cca99cc20f0ab94cde17285d8a66b14fc2ae5333838e0e426b1c033063e358a998c29906594cbe1d68434982b30542c985991715305660a8597172d2ff64fd8bfd25aa2b32056c05301594cb62d7855895a74b54569532b875a1eea994c4e909794c9e26a8b70a6370bdc13140dda63635f406e53258b8a15fc16785e4a6374c6c9775323842e4bda990c5470c114c7e03e826ca63b0d941b082d705114c6e06e93198b56465a98bc31125ef0cac97b8550a62b126425e920526270eb4988c05b07d14c3e08f8dc290cb150c110855a8cd3219431442258a8608942ad409b8cd2026a97bc3bf023e130a976c49924f7017402c84c293db27b410b9207157143de24b8be286b716ac8a740dda5da4bdc1ad847d01ba10dc01890f70b920a242d586350eaa17ec93d84850fc943de06e808d21ee19121adc5ab06b54c3637086d0a6170f2c255530980ba0faa983c26f06c94c1630a8628a6070f1426488129d873b0c2f952f38be609bc979530189964bfe10b8ffca5fb04ac8f652fb879612c2605cc0b0b414be610b9282a5ef4bb497752f58bea17dc2bd52f3861e0d92978c6010c0a15ea977c46708654bb694e85ab100f201c23987fea5d74b9c8e387fea5d31b0c36852e7870213e42ff8642a5cb131c7a551f1862218642f950f786fe0e0487b43e18ac2156c1f091f0a5c70c9c1888a96a5c30c1c1cd46e58dca19ba96fc4cf16d5261e051898694c7298c19552dd865a0ca42f885eb0962152c31351118612444296dc61b0c7d433630c90cca5b316dc2d052d780aa02d296ac217240d4abe254923888830f2c8e28441052e3b6a7d3c3b91f4d4a7e10b832ca4a30f2c21e524b892a12b249ac9350511488e17082aea3f7370c56a4eff8b123bfa8f3c3290be212c28e1c0fb015d3bd61078326989309b4602cd8705692ffe25084f897f718048234be9811e0ad25e6c3cb09652f2e1d9846f08612f1611682ae8eab1d543214b3583660d8a591c5b720e10d6e1ad844905fe0ac2489c1c70386244a590c2fb00fa099a581c5930b2e2912580c467086d2bfe0e2852695f749444a84a7d89aa29b626c88e094ab071c4404a2189d212fa4c1c5930b2a2e623f7c3df23cd1f1600a87ee86b70d6c94e89830f89037601280dc943f04ac86a4995823e0ca24c1c0ab08e6260a4c3c147032d260e21b819712ef00bc4a2c01d028d037606e8436927304140ca47c58c6a17d431f435ba53a2514510835b1306287c101904504de106c49c91c5130e1f142d285a70b7214cc4bb8b0102e626424c3cbd3132a2c8c5814983943e080c822826f083624e48e28bff0b4a169c2dc853312ee2fea1adc94506b6261c4c1826f15f605cc8684987a53a25141ad8aff130e2f14096903a9443287c2f282cd08ce2c8250fc47305b22c823e2c7c50b4d0d6e94e894512720d6a4bbc61f0b0924e6105828f01c610dc1dd8976926b0b34925420b841629f21adc26f0836295449c91c506b6287c5368173126924e65108a6f12722c8e0b991c296430a3c018843694f3133c5b84a73861e0d824a2d23f1289298e2f884ac930304142484977875a15624a2d14f253e4a744a28635244617d41c0863f08e6120c53c49738b2618aa4b2c8650c4d2516137841b24460d9c1bc894512ca25dc5908bcb238a41544b9497792ca2514137841b130217b42d3496594c62516911837906ce25145e6897720aa2c8a4a2d22306f2106c1378a7307022fa42398639086e29e4017801d07720eec0528149255e30140828b35092e31244cd8965128a185c42b4c499dea31245a34b35966a31244c34be98c7e184c5f491fb17ed29e621b8025244d29ce53f8a7314aa285c265861714f14b460e3818ca59314d42c3854ca4ab0bec92a52bf89c6409a95ec61d0af546e626691b8a53f11f494f52b98c36464a438c12d025621c294fd29d253d4abe304835d0c854a7e21b802505020234242927b01c9298e20d8a62a4f70e0493d4a6384de298a590cb23238a2c8293dd19b0c852c068e285a5160616e45804a63a38a298a8e9c12d24f529f60fe855a94f329f48e98a78a53b13e42fc8634a53313245b84981a38a4a644c08bcaa5332b5c4cb812d1b8526064c08ef58996)) (q (ReplayFast.packedGroup 6 0x242c0e58bf90fa627e24d4c121156623cc8098bc281470c6498e802300363f241bf938f0c22028c31a85ab27ce4f92051c611271a028c081c5b50c69028e18c904b263a008c1b284931f920e0445e92270146065407e810304cd0a7e1e583c916a9048614f8121115f4e345f2429f915e4e2c14f49a3842e481c55f4987805a4c72486c4c70c590a7e090890d130e268c1879371053e047c1948a609347182c30d821326f612dc7a54987863204f49bd490d8c16186c457812127de0c3c18c8a61064e085c4f948afa6c6182c45784991afa387c27e829f0c364a5c09d821326d627ec216836306fe4f9a457c90d064a22bc9b8830f132a0a7a486c121130e2982477cac513e9233e10b90929157132428f48a380b2452a220c4210881226e08f820f06791d3e26688a0895f0d2c3184425877e15421b7c0cd01c2124214fc19326ca037c0d990508427495c98e4121a6c604820e4c8dd15364f0c5ad41298fde0f5c9b54121895e182c31a85ab271a228c45588cf024207240948b8d14de246a0e4c9e314de226a094c217240e22fc9a88aa4824304849ea89dd26a2225a090c325053e243409085950baa16dc96d88ef2745048648689d9111627844d6874f03960c44194812102520c9c1c583910392084c1b382bd06de414c2db907108461094843490d842e0b944868595145d24369038391039622da467c3250c1618d430d890d0c0e27ec27e8363089a0d9c0ca81bd071522ae45184af0c1618d42d5938d11562d044e792d5152122ae451860b095e18d49c688ab1626233c54684d70622149c19481bd023e114c0cc48ab938e085c19385ef0622153c2ca8a86914712bc30586350b564e344518a2b1156291453788b0915728ac4d189a727a622aa4d1ca2b1462268a451c8a3063204f490848ef89ae2242451c9c3095e182c31a85ab271a28b44e488a3135229ec52288ef14e126a64d493db115526a6518899f0b2a26a2518c2e5145e16549cc889e935326a44cf8efd134d28be172923706ce4cec8294a2d8c360d2c2718630945316542ea49fb863e0d749f649cd85b2414a451ca3726a2228a4e4ca25145e28b4514924f1461271629b85a2938712bc30d860b277212646be8e1f09fa1fbc28b842d252e4d949b5813d1219261e18c93ea928b414c23c9216921b22f49c7931d06ca0d8400d8023005a0b5c92c838101ca12644c348bd8a2a10ac27d48afa3464c72453c4731f4e10da449c06f2271223601884a2895f4d8c25747a5842e0c9a257c4af271a1e94595935112051e965898f4b098e293447044afa7e212bc4e987a5111a4d4444c92d5117922369a888ae8f4b28bc4e692d5151d12be25793f1271a24344a289c3111a0f1c45393512472085c7a584c70f4a224a453d3511e96131c3d288a6938728ac4e183c7087a48e420d8217138a497c4e44945a71a4fc4257890d0a6e27ec5218a89271a251424c8d7d09fa140428a93150862131c0188521263a072c187932311152a2654d92d513b125164a28b5a948728ec51b8d7d27021404292889e93f72c3c5858a2513822a1c24c8217262d24364fd890d148622364468a6f89ae29360e58a278a4214048ea9216921b27ec486842120e216dc96d850125ca14840e588da93f727ec5138a431387270c96a8a88944f289c521c3c7269127ee29b8b0b144a2c244e08a87042e0c44983860725ed12be9f884ae93a72a8c4f092d5148524364e98a9525aa28d2477c4c911db0f2440944af894a4e344a284af11da2c9c5bc9351121923b64769303147e49c447048ed949a49c447744afa4ee2c9c4768a6f25322dec48789fb0256085c25748ed91da292c9a888a71172224a525ca3b15364f0c46e48ed91da292a9e1c12b1b8549de24b927707964f0c94c84aaa7874c0c210844113ad49de24b888d099a49dc255812b079228d2983c421260e47129dbc3b107d14eae2528a5f276e2f741e58edb0966085c0958892928b4eac9e184f909fa4c7428a8517064210c44a293649173085c76d48a18796204a446c8ef1142223496a88b8a7e30d2c1b953efa63a0d940168031094649629f6d05305b20a229f5d04b069608029e1c01b005a4f0a9f4c193032a014c0a353c9a7922d629f3d209236a06529e5d3cb16d5492e9258608a7cb201c27d53e381c2122a9f0c5b71e964b6c26393a2a7bf16dc28092daa7bb046c0ad53db899a47a29eac2e527a94f6630f8640a7af0d241b953d5a66e0e242db836720a54f4e1729398a7a311c421953cf8462157283ad0750d954f368258336a797134448053c989ae23ca9e3c13904720cf29e2c431003a4f0e0a39394a7830d348f753bf825646ca9ded3952777015c0cb53b989c63d2a9dbcb9d11db2ab41888329025623b29dac20f240d4ece1298580a763180482d53af884238ca9d6c2e50bad468e00d802d23454eae30384a1263a006c8d1536386f24d8a3d2c5270a3e06f428081950f621e9427d53a988e210c29d3c11f03254e9626593869433400450c53a38a02147a9d0c24b0b014bf626992fca5e714ec9798764a73f1404321539d8b5215b29cdc5a90ac14e660e58390942740045094a0da00228328f5d1eb09554e5e2808f02a72b064c0cb80f701614e4e00d803107cd4dbe0288266846708cc2b051a3828e4dea529ca53148e29dc2648a5c94a7) (ReplayFast.packedGroup 6 0x11fc24387e493470724012860f0c6a16d44d18601135214a432149af9502165452349a98c1e0e0485e89d2934700940e4860f0c6a16d426f87c5271e14a44d149a584d6013c13249a394b2281c23d49878b163072423c847039122862108ba4908f0c64423489b827a183c31a85b511360c6409e833d130e4e3c01284df13521f1410f89c314dd226e22784c4889b078c220c34723dd07260e4844d063211041878a7b14ed110644d844d063217ec0e48ab922fe22842208ffd042e26d44099001079626ba220ca0d0796110440989a48883110450948a18bf645fc4d1489b889a0c640e4889b200226c244dd00125fe283a226cab90392226c22688a11372400497f8a169143226c09488a11366400440983c91462282a450ca1313e111360e4844d03922ae40948ab5004a1204554489b825218448bf8ac5113622844fa489b8c2245fc44d88a191424004555489b8ba21844800889b139d2b16094844d0c2245fc5548ab4957f3c0c103837f23912aa6800930715512ad68008ab495730724547897303912a465378336951f3dcc31449ed892e2c9a4e9d121032911368008ab883b70f2c5d241c98392076c18c830f14d62f0c1938329042e04ac44e41db889a00948a785b5151e0c6419093e9004a18040ed90bd0c59268e18c83210c0e009427c84fd0a164f12476c1db0a56290a3a7c017028e3132226c44d063227b44768a910e9e2ff2476c31914cd1d3e24b89d2889b009418c874f089a2b1447689a3157d2b1652f89f1042e497410b920715352afe40983c913ad23b64768a38955b143427c474f86321d3a548c025089b453c300860709f213f422691450329274e25583c913a52a3e0f193c0951b008c98e4a8994724f0c46d4a75a71e009498e904f00460394215850b09f529661c08360949b0f1c91c48a98796293236ac37f0b9219020e4c9950252072430d86d51392186c30f861314ea22a4450881307922d5a454cba317ae108497946d58c362f8a0e4c995039222a436a89ef114227a236ac1c9132a22a452c83251786228436a4a7597b24c2c5d94a5983922654454812914ea228452c8a4e94eb297452cc61127dd07264ca812917c604a452c89f117be085c19285370aa207249d583c71739296609493f114bd29361e48b4e9487471c31f4a0786fe0d7c16c864493ff125c4f548af915e0a22454c60b115127ce1a3839c9393125c5e14995804a4e3c1b0931d06fe0e04457c02308f522a609493ee90a7161c2dc85d6900f0dfc9af835e88f7120c23d80e4825300949c7850d06c24c7497384fb06fe008c403904f117a0392090c607025100960128121115d1e4e188899520010486090938d004a2b04809890282434e3452180258242009418c879314ea2b4c4ff4793824200943038a4d10a61e4c26384bd077e22a4528889509b6276a454c0250f26214c09083191152136c51e47938f26293429b8121004a0c3c303932313e51e4e012831902422724429412182421e4c50393271242135c5cc4a07804a1e4c52c8a07061e29ee19382171371281e52c87930242281c52680250c0e109252cc793004a0c640908a7714fd27b64f68a5894ef400450b4a51842e48e24cac4c7132a12fa4d1c30f0f491e4e4d18a4d10a614dc012830f0c0e4c8c3c989b29347214c012831926fa4e1a429c12113f2214c5268537004a0c3c303932290a7009418c8a508147180c24d9346804b00944f980a3004a268a427c54519e5212e2a393a0908f04f4386d04b0679028e051870d149a4dfc263813d098a0efc089813d067a083c012938f024229ec91d8846814700949c78121109e29d442588530145213e526870d004a213c0909382909f14dc012813d067a083c2a785890b26213a4e1cfff11df0f5c261484f827a0cf49c7812114f6211e423884e90a704f453d833c8e1b00940908a77004a0484526813d067a214c9c78a7a804b1c3447780248f271364448470d8e1a270c26c8025149a22442638217065a48e408f8792937340044dc49c3804a278438640258e1a270c012937c93871c340129386884b085c21247cf8a021482212c32d064e047c2f7842509851e4e1df84c48e1b048401289c314a10096526813d067a00949c78121045e087c38690010f2629ea386c4c709b212fc3868ffe8e43185c55e4025827a0ce41a3813d067a08bc10f8121271e29ec9c780250e421f3c06d81cb23aa0d7a53dc22f043e3ffc5104a6f843e08bc019432b9d860caa528c12114d52936051938d17ca29349c680a31776132c9c6900115812936051938d148704845f74a31842e4a7c9578ffc945b164c7fd4a1589963ff4409854b0c5526d680089b494274bfc50949fb8b863c0c8bc85e48dab293c96a8ab08cc31b5433049f5a0022b324e7cacf22fe2ab244dc3cb1db6226c25945d7a506175c14989c4935304e4117833c8d670ae435940a3a6c626a405189a313e5028e05189a914c127268008a14935326a44e484cb139e27867fe8217136740044d949cf814626a49d289c98242028c53589c395924b544fc49a981461d3e528874f042e27aa3a7d2071565028e051874f13524b7c9ae49a9814604845f5474f9772028e05186110242270c8bf89a91392498c55e88bb0e9e2aaa4e4cbe312161d3c5d249c3935204844e19263099625cc56349c39666)))) (q (q (q (ReplayFast.packedGroup 6 0xe1428d84b5093a332c71f803702e201d432d869b0b06075493a819b02b14c0e0c38183203606f45ba84df0a62333c70d88da9c4300649814ccf83724292389ce210e26333a70dce1b02ca332a357c1f705261aba633c2c118cd1ab66cf8d990d5a3672567c10b159d4c0e01783e8a5f300c401792f8959f067c0af8187007e2b3c0ea52f986460ec297bc5b10ab14bce9b281b103254b7e00c807ca55f15a494386ab0dce1672951d1c107ea002e005801120dd4a7e94f81cb038e21e294fc8cd038a253a94cc3ad2751355e98685be9a7f16a48fe4c679a7e355a341c68318cd142e285846709fd4a5e16e87f4a513017411d46df869608c49d883368777180c27c84fd07764ea2282c50502f61a3436f52779ffe12f2931c05100f9085610a90c6a4bb0c041cf525780ba29ea7e8cf4b098e289a55fc26f052e2afa213c56f0ad23f2a05fc2bb1fa102f61408024813b0ea422d8067010e069433a90db0db242d4331842721ae05cc04e4013818a02fc05e8012a1e701848794c1d807204340c080ef02f6307403a523b835a319a908c4612511444e08080690376444a8fbc45b07520fca8f7c10d033a05ea894c51d034644a233cc0390cf1477e0808529139d38860b581651c413af60b28ebca3bb0d9c9cf51d581e201da75ac16102d63ad28dbc6010bfe472c27c51a389ca29e28c2c20f04cd420e23181f52105457e1898358a187430c03a514b82c2057c6924343862e0da41a151458b5a0c042f24cc582be331289cc0ab234944d62d791f69ba706ec6e9471d81da1c7285bc0eb216d08962d88224a157058c8af503d84ee40f2849d1b707e5420e2b790ab022141de0419082a09f4cc41c8501380b641340a14fd98a8a0ff27d5c61b0c7e0b7c90b4fa3845a15b27b9c60f09ce32427b8c61f0b9a19027b4c61f0b9a09342be4f658b523d8e4fd82069ebf016c1f34f59820a432a2a9c20f0aa53d5e0f28e0e9ea30b941c645c78b8e4772761c12709593ace1cd8e2985a64912707c37d06f603923c4c53f0f1138167408d6d02c23b326f8c089011a115a6f7c08d09f937ae4108f709b1f17fc300811c81eb03d40584d218a820f6c2ac4cf583c647ba389c16b02be33a2119c5a907c608ca26ac71309aa136438347138e26136c3f04cf389b61f7266cc0d709153076346865697fb134c26788da97cb15dc3044bbf83c606625cec0fb032926d61f189b496ab016c0a34b41819e4612584c2b3056a0bcc1474a178472285a569d2a11a324a8c6684acfa0ee04ba566c3db0936130a562c08b06c92afe6f78f63052a3d5a55cc5a90ab529ee0468a7a956b06ec1b04aab95563e8c70782971ec92aae555829305323812555cdf1052a3d62554c0cd27c52a360fe828c94ff0c6419c48a197c622845fb4a7b875a00ca53cca771caa33640b28e2894ef294467a816b1d6529460af81611a41283650689aa84fb167c13e43b9877210ba518c4a109f24ea427e4a2d93922f8a50bd01513d604cc19c4a138626496a507d37326d92836511827514fd281e2ad86050a82150c19e89f5826600ca4f5c31b063a00ca4dac3db1369278602b913493a7279450084c913dd273e235848a938701946c749b985ba093a4dac13d136526564ca93649367397c19e831b006526c609e833e8417082c14749a99ffe00cc09a84be934746e49e44117822e04643044995836a064a483c1e101ca23ce0508194915f127c2184015a6c6005206dcbc3121613445ba4015804a120401180db002904a6267812881b7036c45789d709b62242457c8af16e2136c48348af9136165c26d92f91149226e54c87c5a5aa28e20e4c0270e9d036e263831901b607242efc9eb099e275a257ca79177d07260e484cf16e628b458641c996b204a626d88f282432edc2678b68802b04a401184c7002a07244f580db0c0e12f43ac8120825304a401184af098e177c5e18995061e29ac705890a8bbf036c30384bd0f8a0efc090886914a21e1a257d2e50045036e2ef80da8393224426889d68253184431a87510046131c094861b095d04a60de89f91136072430883190252186c9f741c997f21f4c5994023804600940e4860f0c6a22bc2da81e3090e3a8a476c59517f122be01288478c1e18d40f1875188a60652011c75113c2008a3a8c023108e4e1a00ac0150ea11fbe24d805d07d10ef606782d105b62692011c8470392183c31a83bd0fde008c4768601115d23b60118360915f177432040238c1e00948bf86351e96008c303860106ba2ab445785110c7a10cc47640238702009498e8023135122be2ee863e8fdf0ef40e4860f0c6a16d44d889a301b700949c78a5906be22bc14282d90c8217fc25e87ef07ae036a4d8c1c90c1e18d42da83bd0bbe268e303844f097923b61a78fab17ee3f642cf8fce8bbf0e041bf8025271e2a3423d43bd934626cc300831f0daa0a241b189b30c02268c01281c909be1f141de8c4d11da064a1dec9b307020c7c01289a30c021b541448607155a18140e4860f22fe211c26f834f0f8a18d41a8813b097608ec2ef85110a5610cc936936b077a2afc20145df82fe3c0c521863f049e02243b587870bbe085c4d849b3839200944d184df0f8a26cc012938f14b214a48ef49b394b2072401289a309be1f144d449b19e9a3d7c6f58f511ed207e4021909e9353) (ReplayFast.packedGroup 6 0xa441b2827b1dad35e60458d5103f234240448cbd01aa034c14b922104f60d4476b4cd581163544044825504a6356c1568d2d05261d623fbc0d3019200ac0138017105620dc1b987f71af220942c5834d06960564678870719aa34740f7848107d13356013801702be059c66a90631b0535e6412858710611fde0448cbd011a360400b80291af210ec3fb88250a9634b41a591a50475141e27d850710850f862d783e0a44700c40178322a26b16b48a742e787ba0b9c89a519f8c3e4c828c4c49f09f90c5611482ae82470c540918328a2a703f4027515186f2442e6f48090a1db182c30784e6864f17bc19346db8d921b6a875cef30a9943a688591f6a1c7078c29850dd882a3272861c2bb0485426e28d848e9fe703ec22891bc9fd704b44b34fdf8c6617927d1c98f025a2f3a7cbc60b0c1e474247ac4cf11e93e56306860f22653e46306860b0c1e3e4247ac4db0b2e23d27c8cbd517b616545b3493d92f604ac49e4f7b8b921792774c5a91b921792772cf891d9e0d047de4ec78b1a189a75ec34725c13a9e0da9368928b0de44a292171d4e414a759c34d23993a9e75993669d4b0da47fc838904de488a74cc36907113a4e14183649d23006c8a84e8f81e243a2735c053016938fe11685b1056938ee11685b10ab538ae1ee84bc9c5311e47144dcd80c23732713c2c505820ae47bd4dcd80c6019c67842eb85d643a26e4d2db22f2414a6c2c10b033e4d5a07ac04b01e9357e02a92088a7314dc3cb41d38b623e8a0bccd5f02f2074a1e1c2990022001c35186630ca61c7410d85390786153208cc11909f135be04582d91eb1357e0c381d29a6b0b1c1234d318ad60b1c8764d0f8b9e11e43214d0d85b20a3a67bc4690805338e707864299bf0f1c2a64cdb820a14c266bc4df0c592b3e2c98ef88df31be47ca8fe90ade3fca37cc6f91f22159c7cb46f98ad615a47f545838b0606140c08dde8b0737340c38ee8842308446d345579b5638fc0c18e54842339440c18e3a83a7376c0c08dc882f3061477241319cae36bc0c18e408183061c0c28ef0812f06f40478195203604c425d81790422107c2c183850a36183c06082910c6a16cc04b8557159d025e0758041012e199c34d81d3033a343220fd2a502e2059476640c1818206f409884bb0a62183c37c40c1842205e409884bb0b06406c1c2851b199603040de83a10262016c3078335028200b420f4ccb999605c40b28ec69997332c67446f988d61be2060c0c1159f2b3c0b88ebc818303ac88e909b0cce030434d81d29997059c6af4acf9a62059c67149f3805a05022abc05b066a155c7ef487987b616d239dc02b07d115c601b80968773023c0ca42118b0606f4047819510f107ce08b814083af043c0bd4179837a04c425d90e30a6104c680d81bd02f2075c0b681310a62332c53c41318a5212d40bc80eb2036160c252851b070a2b3c1dc813119ee068c0e986970d1a337c67b91ef248e15c2098d15d096a05e4075901b0b0600fc28d8385077202049238131033a074c34b86950d1a198c8f791250132025c108850700ce07cc374464d89de35ba283cd8509de3602108c41d1b1611846c041f385220d4415b827303e635542778d5283e70a1c016815a826303ac80d8179077200fc2c18081070a146c30784a51a1e342468581a300ce0ea40e986990d2e19ec33180970522336c326813103e608441928cfd083f454c94441d781d6406c2c18179007e129428d8385159e0ee40eb86990cf604bc41a810902b6337a1dcc51b070a03ac0bc803f0b0605ac69a81d682f3160c0478bbf02f22572138c1651c5507c601b873a82f34574075901b011e2efc2c18081070a146c4f9819d03a61a6434b86950d1a198c0f88cd719aa00dc04c809702f235f474990191d1e11742834179852210e4030819d0a5211ac66584bf240a3a4471383b902e205e40878e8f10f60d4420f841d0c9a1ba40f98271056e0a1c7354cd7870a03ac2c1851b203627cc0ce81d30d2e1a3475292cf021e05ec276901919ae14a474c92ca9d4b0e1407585830a36406c4f9819d03a61a5c3468ccb1afa406466b817b19b704240ad4cd79d4a104466d84ef19ad3a9674d84ef1d2d332e29481b9097e12740ac450789de141a4f9d15d24e9160e665858313e645740c18187233d332e4f9901b0306061c66542eba1d60baa4f9c4bb0b0603ac80d818321860e1428d90dd1a1a3a940cf81d50d3219648ae918913e63422752cea519be10647534d0da60634340b28ea4a187406c2c181bd218614c425d915d0306061c93acccb233f38ec2088e40a18706f4307846b0df20e7a7efc3e9005e05024f9c9f3081e103468849f39a1a104478646f98c6a113c9984583837a1be44f985830df204dc8cb84bb2036183c7ef844f037a14c402d8183070a146c99d90c30e0e49d48bc85b10c760e848cf83e8a67714c40dd8158a64f0d2481346f9a32e06f42c184bb0a62016c80d83850a364c9c99d839f089e183c31d837925f21be493a533b8b0612ec8cb844f037a14c4235860f2663460c083848ca64f060c0bf8141022a430e98190c2a64700dc03a530382e2059c66f50c381d634347528037033e059486181d48b07160c25f84c726064c5e314930d8c2e2a62983c0cd01c2123293ac8d7012a222a2c1c1bd01d6406c0c38183011e)) (q (ReplayFast.packedGroup 6 0x32404480170282079c17180710dca05840b58e9e8dcb386c71646918d221ac6936906101a603240f780270c36335c3a74691a0c2034c06481e7002e009c0a080d701aa034c06486b10e663d4c70f80891e9606fc34882e38df60b8c3834691811a05840b58eb51d623abc27786908d63005c0138141011a022437280931ca61c3c35887c101aa022401481c31b2e03a401b8e4d0ac615ac1278e448dcb1c9c6e187288d63034c013834d02b24a82348c4110fbd15566e58e2e87cf375c77081851c850b8e2088092837f035c0698e1f09be146204ec7ad04ea20fa03fc2750f5a10843d34013802601fc04e853f1c7606fc10880d501920c349ce82510ded08461bc9374837f14fc0df8e3b012106fe29f80d501a60e0c71d80d50192081c186409d8026183406480d5013a01fc0df870b061906fe03f882b003d027600985b100fe035c06a80d30112022c92a8e3b05fe18142fe85cf06ca0e0c320407f8c9a01fa049cdcf042101fe0098093013a15540a680d50052093c133820f00fe1e7c903878680ff004c4308093013a15541bc83e706a20354014824f01a6023403f802701163d2c0ac81bf0d621d8c3ac82e31ab635746a58d031a7633a422d82c103f2069483742e39b9a004c2a4808d00fe022c171829505ca1a446808d5319ce166c0d2845b0dc91d66046808900fe022c65b8cbf197a32bc65c8cb5195a07e422d81a525191ac604487590d6232f42b58cb48eb3356c2b58d3a8d63373406b80d5011a01fc04586910ace15ac69c8d4319fe33946a482950572116c0d285cf0ba241a2348cdcd011a022c6c08d511a12350467882c103f20a540d2810f0ece435c35986b108461a440be4555811238fc3b643e781aa00a404e824f012605341bc878b0ee20c4477a8266813b024c009809d0dee21843b685550eda0de43e8874d06e6094c1f346f78c3e4a3a2aac08b04b20d949d883790fa10276009853f01260d9c30f857b0b02170c430809d04b20dcc43592370ed50276009809301aa034c1c2853f0c3e15ec2e1858110c20e0c0a6809d06e6094c3ac83e78112022c063c7f7018e32cc1498cb8818f0a5414b8d2a813b0224045879f0f0e21ac3b582e51a9632e414b92068127004c046808900fe022c55f864d07ce1bdc3cf88690fa24dd493287b90aaa0da46838d4f197635dc6ac8ced04ee09d413c80ed08b60ea40d2810f013a031c84384210d22024c0bd43e787ce485c2808f4b098e14a428f808b06c61eba661c5a90bc90f9e009864d07cd15560458d511aea34221f3d053242e0dcc7a5861b06a2035c06a80c9004e00a436f832307ce094c94785cf0b5214a466185551be2122a661c5a90c1a18242ac84b509c50f9e30680d50056005c0148267049e15d42b693350c1216bc25a83e6957f022404593751bea0242430c089011637d200fc507003d004e326801290570de417d80908edb0354069809107051d861498d9e8e9336642a58da48e3b17fc27e464d8192005c03e4013802620ac3ee858b104909ee0c181d0803f4dd48e680908027158c00f808b0026081c13d886110d221ac2ca871d0c9a47341b180908c9b1934430471d90d221842b185070c9b1f449ba87b900ce0234044807f01161e7c9328369197635dc6838ced1a9e116c1d4810f04f20fd4365864b0086010491c450781160d8c3b6427ba42e3d2c10380c90a52408a009c01306e621a4046808b1a9a35ac13d859f1ae509ee009808d1ad634141b9863d10221934421414d8116480a009c01f04f6004c1bc876c8027141c305861f0ac60354069808901161c740098383029a0d441298255055a1d2431e92bd0c0618141094749801a1d240fb8cfd0de634ca3a4c08b1a023554379c6f3221242fa38ecf4b029a09540dfc0d3011206fc65c90bd214506fe07680eb217a345a0a6c61f037d004e0458507029a34040448cb70752116c30f856300ce034c01381bf04a634a402081590026339a0a6c5070752116c7a584c70c3e158c0a681bf8b0218140df47198ed2219c13a87b6837f0354069808b06ca0e0a0a6c06701aa034c04480270116094c1c1825502b20ab40a68d03197234ac67480410027043c0098718829b02240a68295052632ca0a6c0d3004e05641a880c90dfa1d343a487610d66008c0df814d03ce3382283cf4b098e035406980c9011a02240458cbf1aa6141c38e82531a5e40b412a804103ee0a5c1c182ad1aba0d4437e874d0ec2427c0e1802303ce347a38ec08b011a354c685856300fe350c2bf82c103f218f48b88d8a8a0f023404480d3235a0e5485e427b803e2184434853704f616dc2e1886b0b2a1684434827b0c7a204442185630112116c1d483f50d961b4433190730a0e42c42108abf09de330c6a2825304aa34cc38e8d60957f022467f8caf04a6095467e871d1a05141e046808b1a0235542778d2c84f70224045857f04a60954156876b04f6141c2cf87f7996e34a414c8d4a8a0f331c6b282991a6d09ee0468089011632fc55f8d52803f1fdc13d850719aa18f400f4d7586a635d2283cd09011a141a696c4fb1085007e684808b1aa2007c01580171aea4ddc1a987b899ab022c6a8808d1b0236242cf886884f7187482d861d205a0d2c66a85631a12022c6a880d501a6005c0148d410b0207e485886050d4642d46bc8d2d0476) (ReplayFast.packedGroup 6 0x1ac43e681c307160da43ce470789aa19a400987850b261dfa380c08903221d0c38c8e3089ab07bc93681ef0cd2004c26a8e1f0f161c0439387331c621bfc3b88de90e8e08443b782750f051bfe3c586ff0c420e140e1834f1c951c060f784d50f16004c0a686b10e221c0439a4703802607bc0a686b10e031e2c70f862101121c043d487070e051c063c580d501a60e0c6ee8e1f0c4202241b487910e021c1e72384d30e0d1c46358872d1c6205343d087b30e2e09d43e545578f961f0c3de87bf0f4113560f784d50eea155c38887b3029a1c5c22087cb0f861ef43e392730f411c5e220874c8e2307bc26a87750aae053404687b30e621c444f387670eb61bf43e4874a8e231c6c38887168e37022c3fc87a70e121d5c0b981c31dc51c460448095013a1cf438d87b5038605cc6df409d8112022c388809d0386376239ec095011a022493984210e06070c6f147318e6e1cac39e87310e8249cc39247b38112022c2d68e368e2f023441d87b30e2e216c3e4c1730386108477647bf84ea1d3a3bec089011638da2abc4d50cd207bc01380170aad1dd626a866903de009c00b87750aaf05042ab47758b5249aa3abc7a704ea20123a7c08d0112022c04a8e031b8a10840b987b480ff053403f87be8aaf1dec39387750f0610843e044d58cd207bc00986210112009c00b84810b56135437f872702821df426c85570e9e1dfc28384ea8e9f19a400985970ee51c1e272855689ab004c240874f09aa1d5c3838aff0e5d1d5e00984810e9e13540f786210b22165c3ab873d15fe1c5a3abc5ab0902022401380170a0e050c27585570e1e1cfa2abc8230aad1d3e00987e10b22165c42488450e1f08c49ce46698e1e0c940f78013004e005c3a78e1f0eae05fc0a087c10cd21fb42d585070e2e165c38346698eae0494009870f0e9e005c013832502fe05040f787c10cd2387c00987c919e61fb6388870908421c6a3e0c08d0112394c3e08eed030e37423e4c481141d1d5e0f7926d0e691d3e1928017004e051c3e481ef0112064439980130e9e1d5c194831125ba1e423e4c1ef0e1e0c9400b8027028e02240c887330b520ca42f88311065a083c2b083bf09621e423a7c01303de1d3a3e0c08d0112394c71e474f864a005c01381470112064439986688e1f004c3a782e30cd21cd4092870e8eaf1c5c26988148e9f004c418859919e61c1a283c3dd1be10b8e93681ef85c620c40f7874f0026164c2cc858d104a1c1c3f687df0a7e4cb41df83dd0fee1f621c7c38f002507be1718757002607bc1c7c7850b321dca0f7c0d3019207bc0f38e2505c60e3c0458329061e0c4c1b287ae871f004c17181ef0e9e06f41c785070f821ef4404858d100214fc71d87d313cd1f0600984210f96219c2c68863072214fc1728e3b0ecd141e00987c31082163441e853f1c761f4c3ad438f83de0e3c19483110f350e3e171883100260b8c3ab80c9037a188406a808d0b1a0e3c1c887c90a7e38ec186834f1f650e3e2e98c0a83df07bc0f1838f0a0e0b8c00987c10b321c1c092872e8f831c7c09287428a0f005c013875703de078c0a0874f011a022c2838e351cce39fc3e0839706c639e41a987ad0f4e10843da47c1811236840468e7f0116399c7388861052a1d9c3ad87bf8842279a1c7c017004e1d5c0f781e302820b8c3a7838f0e3e21043a181250a0e38d40b982110f5d0e3e0f781e30e9e06f400985930e2e1cf441d81250652417c1878ac50f6507be0de801303de1efc2c98717071e21123dfc2e300261c7c42884d920021e720f7c0d3019207bc3df80890b6249523dfc0d3019207a401280d3019202440f7438f89b2149a171c0d301920b8c0f781e91bd202446f4802485c71d5c3df82e30902034c06481e7247e1bdc40d82e10e9e06f400b808b272a047c1c78363103a1f0441587468f83023404583910f861f1c3a687a10f96085c7bb438f8f7e0d9c17182e1037a0e3c3e0481b8112022c8bd46f7802e00a437b42e3a47e1d5c00b802910360b8c11d481b8f7e1d5c0098621069e206a415c01310561dc43bf838b0b120d9c103878090570ca4189832d042e1eca40ec77520761e9a40dc01701924c7a3dfd23f0eae032400b80291bd208ec183910b26ea0e5498f47058e0a1f0c3df87f789a6204a3abc757247e1d3c06980c90d62079c626813d023e004c3fb85970fb21d3c35880d3019207bc0f38c4d023e1d5c240801310361c44384849725f5206e26991ec8eaf1d3c35880d30192079c626811f027a004c3ab87f70b261c7c42090d510351fde38b883b21aa20523e6c0130f8e164c3e647578e9e034c06486b103ce313409e811f00261d5c38287c321aa1efa3abc6b101a603240f38c4d023e04f43f881bd00261d5c3fb881d0e3e1664383475790361f4c3ab481d89a61f4c54747f78dfa382486947af80261ecc2c987b68e9f034c064874f1c8e07a2283c3950a0d1d3e72380d3004e387c06481ef0d621d3a3c5ce1f0112009c00b87aa899b1c8c42a8e1f103a133406980c90112009c00b87d103de072c3c587ab832a050a3c5c0890322395409387448eb3053404846f785fe08ea372c297052a396a009c01301ae00ac1fe438d838e0e32358c14d0f55004e00993f1106d1a461a587fa85c7022404591ba8027004c41b90610d221ac4069802702b2))) (q (q (ReplayFast.packedGroup 6 0x10446d283ff1b4d0bbe0d88d93211a3652123c1b3036e365c3ae8d9282ab06ec0da87431b2d03666d5923502e206c46cb40b98ee236bc05c8d9b059215a406c8d9302ca365c0da81b3244a36b46d18341048e1a9c819815481b30b240cd81b11b2e03bc3b4855681730184038819b0b3a02e406c8d931b4606c46ca8d97010603bc3748da10d6a0bba3b8c46308be369c3b7d0311b511da620884171b4e1d7e8ae8da48b3b16740d98d970ebe0594370c24519551676122859d0b83020c6ca459d9956368c165819b0b3a05946d08d9704aa094c0da8d9f1b5e36646d680f10ba600ec2328fa921e61b8420884170b82369c6d2856307fd16766558da305961d0c6cb81b51b2a36b4232876900763664128859d01e2367a3b4c1b51b5a119416580630336423c07887618dde367a3afc245037636b42328d95195603bc05c90768e871bbc3a1475da1e236523a1c0df1b3e0bae6558da3070e0af407787191b320bac14882931f363672377c2551b410bbe12a8d9f070e174c177459d8106066c2ce90e481b306cc0db8d971b263654077816520ed02e607080cd01b232ac05c82c505960afc6ce8da31b3e3b140db8d971b2648940b282511b3200ec37746e7a2aa369236ec061059215a483786e9000a3b4a368c411018a02e415b83a90da2158c3fa8d990076424a368c0b91c9a167601d875686ef36941d2859c80130024122c2591b4100266d780fd1b361b9c89780091b4e1d7c36e804f1b3a007401a8d990e9207e43b04009801236ac3a18dad225e36943738d9b1b5e004c034856b08120e9423083f50da241cc8588d9d05b209146c981b11eb109166cd8daf0ad600246d5912f1b4a10241d287431b5a11841fa86d120e642c46ce86cf20661b9c12283411b4606cc3ae4245848a00340aa40098dce366c6d7801301fa01a480d8da5082611b43b48da7074a00246ce8ec505b2368c8da911b1b5a364c23083411a6100266cd8daf0ed2369c2b586e720363694209801301fa01a41bb80df05be368c0048341220a1aac3698f2a86ef366c2368f59223606cc6c98da31b2a0d041bb47699b361b9c3af8d9d03f236bc80d80fd009e01f46cc8749003a00d43b0d2290ac642c435186531b42086c13087608dcf406c6d78d9b1b6236943b786e71b56104c39287688dcf36c43b78daf1b3615a48a98d990e924a1c35586e70a5e166c31084e88edf36bc2e987388ed336643a492ae8ecf105c3b1c405075636923afc47701fa01a40458ec505b2368c072911b058e06d46c98dad068248940aa868720e64b143a7475d80d235ba124c2b7059e0b446cd8da303f20d04124868520f11d6e3ad810119551d6e0fb820f0af2369c6d7856301ce034401d841100ee393432b8da9020e194c6cf829304361d241d6844508611d5e6d082531b311d3e3928d988e9b01a407f80e48e970aec1608d9f220636723a3c3b7202d1d0e07e852b23be408c1ad84e88e8315ac6d7473f83523652393c4610e4e36b239ec3991b411ce66cf873784c2368239ac2d908e63b7c21880311e6e0a22176c29305d916762b38da50e92102490f92e90b391cc68188da68e5f0214963472d9b4a1cae222932a8e53004c6d7472788b636a404691128aaf15a400085568e4b097c6d04009a14a364a000c00100121ce238fc06f1b5e004c2e691b48d53364c91a86a88e3705646c9471984a6368238bc19b21491c462359192862b16b417f831482f305e43bb47099e5a34640b48eaa8e0f05a40b781711c391c163828297052636ea382cdb7052a3aea381c7030e0a24a409589248e0b049409389a08e07223c436812d110d1c062bc847705ba1d7c20246ff9d96359a37ecbb118251bde28891928cd732a4651856f18f119a602e83ec8aaf0b2433545078dee0aca26ac4d50ad215ac65244d598f6159c63b438f80ae3e52171c00f07e5084643f8975025624da0f7c54b16bd062e07f9262831314ec93c409d860e09b204bc217218d01fe09e8c4c8027004c04481ef0cd21354171807f012e02743bd87850f061e2c2c681910f021c9c29f8e311c7609d43a3409d80fe13540f78013013a1e2c42085990fbd027617187f1012e0d4403f84d503de004c04481910d621c042c6818904621e242d7833d0c0e37bc39b875b0f861fe404a809c812f01fc0f78097029a1eb493686b10e561c0c3d0409780fe19a40f780130ef61dbc70f878b03261ccc39386ff04221dc203fc18b00fe1354009814d0f6e16643d1407f85c613540f7801301aa03240448351012e06440c587f10d6201fc380830d0a0e166411887d50ea649fc397418b89aa19a41c7407f83de022404b819105c61fc4358807f0e821c9439690810e5101fe06a80970d62034c1a882e303de1fc400984d50e0216340c48789070614fc9e783bf0b5e13b471887c11bba1c1403f83690f35062604481910e7e218c9408762812f13540f78089012e06240ca87428313025c33481ef0026022401380170b321eac0448189032a1c9a0c4c13d0e5d025e08f835105c613540098027002e05fc0b9814102861fc428387070b1a417c0c580970e12025437e40978a0e13b40c481c5012e1ac42ab40978fe21d8c3ae874d0a7e025c9e747078ed21c643a788088a0f16bc283418983860622171c4d50e0e05343d78013104a164c17187430e3e) (ReplayFast.packedGroup 6 0x1a40028da702fa086c6d8846d01ca0b7416c82df1b3636746d190b1218a1ae4777874e8437369c6d785d30e4a406c1bb417d820236bc0098069000a15ac2b38d9b1b620b7486540bb876a130a05bcd9303561aa203cc079002616746cf800500e2001c3788da70822236a03cc0ef1b2e16746cf8005246a1cf485e4007995603bc6cb859d1b3e02ec0738011000a038c16982cf059a36c46cd8d9d0ad242c435586d300f2369c208817d000e0ea41d28da91b4a056422292350a5e122a03cccab061203bc6cb859d1b3e00146c98da1073201e485e923480f316746cf82cf1b360b446d1834105a636c42b482cd1b3a42c484586550d4e40cc05b814f000601e420b875e82fb104490f417183561c5c6c94109820e05c203dcd971956059403d81110176030c03688171b3501ee394800500f60b4c88a407b9b2e32ac6cf807b1b3618f4655802105d501ee7df811080430b7416f8d9b1f7e368a008c0111b29002e2b791c100160fea008c07b002236c40108027000a0b4c0849106822318f46d14109802211b46d8407b802236c423683091b2600446d88d9f021201ec6cd83411b4618f46d6859d034a086c041806302fa19d4371802f0a1213b4277811082fb0c246c9807b1b3604241a08da3002236c436e8da708c2091a084cd9f021201ec6cd86dd1b4e0c246c98021004e00140be8da30482116439380e5020a32ac3768d968483367c2ce874882fb04242ce807b1b360c246c986f50612364c0108027000a11640728101020a32ac7df8d96821316740088db100f6366c1848d93034a1b746d3821b021200bc07182df05b2368c6ce834106a609043a4817d08b613b4088c4371b51004603d8d9b0612364c0d286dd1b4e086c2b78463002204446cf859d0cfe0d043738da28223004436e8da700f6366c2b783091b260b341248d9c80231b746d3807b1b3615bc1848d930212008401380050022039c2ce855701ca367c1a0846b08ce368c6d08dad1b520e4c8a386f280231b746d3846300f6366c2b783091b2606940418063043619cc33a90730da6044400883fa8cff1b746d384630612364c0d2821b010601ec6cd856f2129155e36e8da70612364c0848021004e001407380e508d6119c6d690351b5101ee016807b0aae16746cf864f859e093a2abc07b0aae0c246c981a501061b746d3821b0cfe36c46d082591b5e32ac2b3864e8cff01ec01689b88aaf1b746d3802d08c626e46d8407b86121b7439b874305b6155c1848d93034a1b746d381090042009c002846d1eb236bc0728d9700f6040432a867f1955155e36e83090aae1cda3a1c7431b5d1d261848d9301060694084821b212d1d0e36e83091b26008401380050e6e0b743a1845901ca041408381011b2e367c65582eb82ca0baa3a1c3090dba1cdc16e85570ac60c246c981a501061b746d3821b1b4209643278caa8e6f363c978857b0c060472373c2d105ae367c6ce859d0e5d09161228d9a8dc3368c9138d9c8dbb11a48b740018002425235bc0050de11ad63778d9a84831a3c86281f9068209022abc021004e001407390ca8613001485242ef82ca09f60828d9680f704140808d9719560594208807a8437086c13e8db1057e1d8213ec46d04360adc0108027005a0014072827d051e367415c8d9f05de1d6c3ab42ef8612173a13ec027056e008410d802f003200b461e936b04fa093c162c57517c909f60178027004200649b5835104360adc084802d094210dc6ca8da9049e158c2bc8da706c21bcc123c63d1b59086e0108d9b036f0b246d8800508da1d2a0b8c2d321950556077817100e9001e355908b0da619541fa800700f10366162827c8173007403e40058172367c0028737195502e606681551b360aec6d780051956037c80d807d009e1d2400d801d006a36640fa80b904861a8c329821b05220a4c1448d9c8173158c2b5901d1b4d00166d781551b3606dc0778d97036206cc6c98d951b460d0405c82ef21b21a1c819800520e6196c2ab85631a6902e60db80ef1b2e03c46cf80e1019a02e406c8db10a5e07562f08490836f1adc0aa8d9b033607546d3856b08224a8c1638da3036e1d0c83d807a83ab05546cd86b7033640c46d4808703aa02e46d881b71b46091c6c982c1a68a00bc0ad4247858e0d0484a8563248106de0d981b71b2e05946c941d5a06236a404381551b361ad46d686b70336038436e8db103aa427437341d5810e05546cd80650336038406686550cb61964848868b24a61a6c8b282c10576368c6cf81b3036e091c2f08d971b263654248922509de146c0be8ff903a91aee92c828e8d6f02ec35a8dad08c2369c22e876e8d6b05546cd819b037206ec0da8d931b463fb46cb41558336055435b8d97001206d40d98cab1b2a36b46d180b9010636c46d0825504a636bc6cf8d9901e20af435a46b78dc205540cd8165017203bc6c98db11b4206dc0dc825304aa368c6ca8dad1b5e36646cf82bd01061ad601d87011b4e104423090f282ab05543b0459d81e603c46cb80091955055606f8da104b2094c6558d990b3a197435d875d1b4605546c981b11b2e3bbc35b8d9d05223e6a0aacda104b205546d686b521224894630475d8d6a42443a1c19b036e364c91281508d6b1954370859d9b5e1d8407080f1236201ec6d2841122aa369a2abc079082e)) (q (ReplayFast.packedGroup 6 0x319a2bbc1c320bd153e19b86010c6110a626f9026864f10a4321429b8b6e0a6c3234323864e153a162c577058a0814191429f853e2d941e38ba08aaf0c141d0455382ca059c660419f833e0742287c16d229114260b58c1c88cb0494095894c88b3187c28885cb0c7d10a61ce839b1c52190220fc05b12ee0faa1fcc08f0e0a3ae414c8ec087df0edc1fe43b5803600b40a1439985b646021c9c0cf23190dde016803127260f841f54341827204cc427430980b645aa17bc3352455084610882f7024e04b445642f791ee049452b42ef81fa3b12176c61f0c850bae8a0864285ab2ba40e58ada8593043433c42bf88ba48b215dc19500a6064a13fc05900aa065a13ec2752709096e2ac8541160109262d69196848f08dc4d9424580a6470a07bc0f70483014c057400380063a1412085970b223042120ce8504823062121c50f09f109062a48e85130d086e0dd8206836f47942ae41af85ee3dea0d5c55d0c0a0cf20bec3df098505c60e1838a82233ef47d683531e09032e017801d028103160628127025624ea062c979024a296a005c00b1c2237cc1498e06817f26740928a80816f381405b8e2302de33aa05bc16902c6334203dc5ad0b66123203cc41f0e1101de30085ff027a130c19e83bf0aa501be09f92ed000901b611a813f067900d60e182e51e423c9c2cf8f1880430b7c924401181e605f2005c00b1f4a0a5c7b3400b85320a547ad400985a6462a001cde1172638645cd40018042366c37780211b360c246c98009195600446cb81650006031400080e71b3e0ae40058d9d1b4e36bc7fb86d10ac636a48d7872c8043000c00080cb036d004608280008017000c15c8d9d057e36c415d90031b35000e00081050006002c6d480110e61002e1848d930012117c22e800a80230c246c980010012118c2308105001736c403d8dac80070c246c98001001232ac1778002800b0c6419e40038042002c6cd85c1000a367c00080e7001232ac030908f006a00f401d80031b49002e1848d930002002465582ef0612364c00085c10022002a010c0010612364c008c19f04f9002e0028d9f0612364c00489c3195500160838000800736640fd8001019e032c0648009195600441278563006629ec1d58da91b4e42a46d740018016000c6d3806f000201b46cd82bb001232ac2ce8061000a11a40108daf0026039416c8d9d010a01dc337872f0cb2158c8d883ff1b4901de01080031b4e01bc23480051b5e004c07282df02e2368a010c0031b4e02dc0108da91b62000c6d38469000a01bc03c8077244e36742cf806d1b3607e40058001057642c435186ab216a1b5c360827f0b7e17442468439085205d46ca4079804236a404380031b4e11a4005806f000201b46cd82bb0b3a001405f872f00f21b8205fc0031b4e02de2b18cf680f3002c000806d1b360aec2ce8011000a086c84a40779b4606bc0d08dad1b2e45a410390248043000c398400b8006369c0058db108be1dba005c021001636b2010c00100da366c15d859d001232ac1848021016e368c0018da700de0014232845d1b6236a416f909880430c246c984590006369c0378001001232ac00287711b6201dc6d6845d1b5242641f780210b8a41ac6cb40778ee236c4005c3091b26000c6d3800900f61c7c92040038022001400580c302b2000a005c009195600042ce806d1b360aec3a082471b5d000e000806d1b360aec0048cab0b3a364c03b8563001636c46d78411048e11846d68111068234d4353908b20661954375800323a9002e000806d1b360aec2ce800a80ef00040368d9b0576167403b8db10017118c00540779b2600040368d9b0576002465580051b5e11b42b58411105202fc85490a11b5236b403d852d00ee3674858908b0caa46c46d28445091501de3f58d6e80db01b416a8d9d05ba36c4000859d001232ac6d785d30e32366485d806b0b3e1ae46d486590e5646c46d2406d80da001484c8da900f201dc6d3407980da0014234807880ef01b400280771b5a11ac03cc72901c901de0368daf000200246558005002603942368db10ace0afc39f90a880d70ae417640018002367a003c445091900066d786b50002004c00285690ad636c46d382d3112500060048cab000201ac036806f00f2366c6d384111b42096c6cc81f5007601dc32a86c92116090c06283f8800309046d88013001232ac002824905d6366c2bf82c9048a44040728d9d000e0b4404290b11b4643141bb83091b2606ac1a0877100010dde0048cab082e36948b1877122ca36b2175c013001232ac008800521fe0ddc6d382511b320bac0ac807886ef0b3c00986b68493092435a42eb801232ac208803b08b248ca124c2411b62004c0048cab000a0b24122910101ca367400390b1211619541248da708c6091a124c00919561d9c0048cab00ee00f43b142458592004c0048cab000a038c22c8245048e1bc46d3424788221922122c00919560c2403c424180260014084417d857e19ba004c7390e4a36bc1208db1002601a4080800502fa11a40728d99048a36bc2e982b70b3a00246cb856903ea090c81f90c505261ae46ce907d05ae368a120cdaf002601a4080800502fa11a4072859d05c200246cb801105ba0b6416f8d9b1b3a368c1c387251b321ab4357903d04370d0438d417d820236bc00980091b2e) (ReplayFast.packedGroup 6 0x2b940ba827704f22d8c3ec8b67084214dc2d3827513aa044c2d6870516c109e613c8f030a02125c1e5900f173212bc4094279892e09e41ab8b99172a14dc21085a720e240141aa85650be50d5e31186d084f30f2c29c8e69172109de572817516be2e3c24b8b8b0842401480785011e062e2430a853b21de1d920bbc93d171d05d62658175169e2d2c24b8f4b06e6131c46b834b24de28d20bac4cb02ea05dc5ad88a91e960dcc263834b096623740958a3a82ef05d4265881716b105d6265894b16be2e2c5bc8421092e2e343f387e3200a403c0b9817502ee1404719896325b62e242db8357129a168413c8277170214f421e8503087e1f1c1e680ed210d252e5778aeb15c62b9c49dc42124a1132e5a68b5912962b94265893b16fa2e5c5cd86238a6e108424b83cb09563be480291c50c4643ba49dc94b15ca132c1e5893b16fe2b3c5bd493b92962b9426583cb12764d243fb493b87963be449d8b989047208c3ca44cb9716132c5c7482384da42e41d047778fb6116431a81e310460aec0ca8e0f24360e7a265cb790842125c802900f02e614044b1894d1702132c3bb8527087e047c0de808f032125363ed87e90c3e3c0422c864305be07845ce848c9297252c5b983cb25922e445678b9492972de45c58b8d275e2e2249ec4d311c124ee7798796911b2a5446b93c314692146016888c8a9f0d2c19f854f023e214249bd3ad27be13c240bc3cb25ca204a3c5c7db102e0c143c5491787964b2248ac4ef1e1124265b381db171d23de97f89da91a71f6c2868e47078622ca468cfeb16cd22ce286863e91631f6c54845ef8a1a14c21abc61f05da18fc1b385b706ae17bc2d148ad87ae12f2449c7db027227d2443c5cf0c89220e1d283d090ff211419e4849827a2122431c13d10c6476a439c8630679219e0b2815f1845218e30384be90c304f4261485b818e2aac0b483f88fe7335c26f87f290af173c31f485589da05ea428c4c7095921268ed88458c0e130a420c5b1232d20fe11491da907b04f4262483b815616cc15a48318b62453a415c13d1053130c3038338904b16b4935482383be23ca40ec05b2775206e5c38595181d205e7078326902b2e2c92d89dc90130b5c39b4805878e385a400cccf214e485a11ec5af047915562dc85d4865704b419543e787ce15523fccb070b2a2bca3fbcc15182e260c60f43e787ce061c0c08dc08fdb183c8e88ca68f431e844e947eb8b5e15b23f0c6290bd213cc39047df9ffe130a3eaceb71da20e1c76447cd80ce118c85743d58952011c1ea47cb8c121286250849f00651f2656c8b4906d22c1a3aec6030eb91f1e9f085d88f8712e481543c38c860f0c29847c18c2a3b1a3dec4db12111ede06680cf0a1a0e0c32247b589d24c523d9c52909111ebe23984308f5b128408e477981161de23d5cb51173e0f245d547a986f20d7a3d3c0dd23c51e8626784cb13b51e760008e6d052a39d23cdc0c5110604b445846e58dca00023c8c10709211e2e1cd8f5707411e26303849b093a29bc8ed4785941e242c5ba84d717d51e0e30086050af9079e06880e103cd1e06280900e8eff18b426392608ef704ac930432b899614dc2598ef70656152c42b44c192e6131c260477789964982060c0c11bce06046ea473b802e1cea3bac1cb20ae4774290477183660baa3b7c16719911da604482ac8ecf361c1564763838625e2115c0031fad087610e822b00651d8666d81e70a611d7e3af893d024e049452e475f91fa221409688b28ebb047442740bf817e248a3adc36922ad1d5e58189ae89930f1426484b30a4e061c221474f824a46ac761474b8626382a3a4ce5722963ada3a1ce2109850b1e16382c31ee91b7636e8b3b1316070c48a4741922e234c0e388828e7f303c909899c8e7b21cc4a581cb12c11ce67cc84fe8e6f18042fd86070d751a168ab835722761a148584731a6ea414213dc19d04f50f0e08283c28a130674284472f885a4622396c1b5231d00562a480148047152401147058e0a081a177c45b2569048e083812280d301a417747298b6649aa004c10700111c9e07493228e4b058c91d471f830247ba07bc18f01ed1c6e1bf93608e33042c85547178b5a2c22384c31927991c1694a89fa8deb03c4726412982c6294206dc12901b51bce8dc93ca8de3145c97340bb875602ea377c4690c911bae02c905884f703ac13d4571852a15c2373c059006648ac11d83db24ed001e23380068dc704ec09a884e8dc33c0c1cc82068dbb1b740e281cb12a51b7652a88d08983189c2f385eb0a9a0ca41df811f09811b462c48b908be317c41ac46c1a00e009235bc1271ca91ad618281df07411abe28a91928d5b18742b68253251d1aae26f84be8d53045408d84be8d4f48548fa46a382e613ca33fc37f06c5194e2d991968c97183495543c388da008211fc4df241d086616e826a83ab16c417d8bc4835b336c24641538b7e3fdc1af412388da0752032c0e9006e01cc32a90910d92020403081ad08c23184847800f02a608fc1fd404183ea019414c804101021a8c1e186630ca6192c88e8123043119e600e9016825304a446d84d316b119d64d193cb177119ce25d841e8c9314bc87d43f987f21c146dc463180b612ec82681468b8b3c5475f81651a7917067ba83531ef916fe16d824e8b3b0da482b41f983f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfa193c4d323d618a41e585e9064e25622a7c6110a733cdc06d802284f309e45ac450b825a049c44f427984f24fc45448a9889970f2c46b445f884241c213ccb6d16ea09e45b9432ba00e005218bc48103fb143455688af09f5048622f81210c362b940fe862f226a27545858b6304ea3fe454b41fd8242418422f8121226a2b940fe83170b5649ac44d89d6862f44d44eb93f1169a2dc445c8a3883fb44d458989dd171609d47fc8a9e82432d6422f812103fa16ac935848115ca2db45ba8b6b12ba2dc451c8313065507f6572812108be16ac0fe926b09020c5c2b291d113ae4bfc51c4317971e153c265412196b2048429c845f15ca4744285831716d9142e5b68b751bd216b428541218fb614e422f81210a1a391c243847f19c616262ff8aac8a17142c2c4870516dd0c5e5ba850b13ae16245b88a9916de0c5c41682068a7314e457285d713ad14e622f853916da16b431a83e523a213842d38c9a8a73117c57281210a1a3c0c5b685e71e6e14e22f3c7db1c8e14342fc85f50486290a29cc5390baf2c345b882751ff22a6229cc9e513be43344d6445f86aa418422f93b906a9117e5b983550242117c29c45bd84ea168a22fc61b0a1a190c1b3860b200e117c58645398a7241841aa4539824214e4280850d0b7a2d7433a851e8b7b048429c850d0a021bcc28f8b6a8a732db41aa81210a7216f45858b5d1fa2072c46c45bd86aa4b940908b6d169a0f2c255849509f114e625784c716b214e425585a787962d3229cc4951559142e2858624895f1434257450b8bce185c3cb8a94895f234c0d685ff0a150d565b98b6d16ea05de2c9835482eb1f6c30f845919c50486257861b0c5e2d64257860b02ea04842d5926b200e14e42d38177092e16f404b87db092e1d4c7b189df135a0c4c40c45bd8fb61dcc7b18a4114160c5c41c8a668b4f2c4c51f8a9f06260da440a45398fb61e8c5758ae7143a3d8c24b8aed0a6a47c454145038a023bfc28144af82ea04842d584af15c62d7c29c89d5012e49ac51b44f382e63c0c103850106ce17c4279453982ea04842578ae303fa256c06d8b5b02e62d9c98287e1272e2d82281cf03154112be257850302ea04842d5926b0a722de45bf8a3b13b24c045bb453982ea04842d5926b15ca12bc281853914a61e8404b854fa50a2e0229cc54f0b5649ac29c8565948e025c4f245399dfe14e450a88f68a7316ac9358a3d0a7229022a7c5ab171e132e3f493050e0a2e22257c50315ca04840ba8b6d0a7a07f42578b7f14762ddc8e9895e895f474425741fda00e17d417f883b1bfe07f416bc28f1a1a0b5c32044af892e12b408f91ff095e0c4c94984ca8a7b16ac9354539a72e147a281c17509020482265c9671ffa18ac2a584aa895f125c52389310d46140477f8f0314810c9e2698ec282ef28ec04b89d88243048483081210c1605d40bb8b5f27e228dc80389d5042e4b8a0bbc1210c3605d40bb8f4b06e6131c19393f1095e2df4522877f0256239a257d3f1095e292c3058f4b098e186c80384cb144a1dfc09588c88997204c2a590c7133e48dc1b48a0a895f186c5bc8a3f0efe04ac470432795ce125c1a58a1d24de230a0bbc12102ea05dc19343cd842e0c8a0bbc34302ee2df458789d915360da491b4177895e05dc58b89e3154a42045cb4177879a0c5c24b84cb138205dc58a44cb86d2117e91b89d6879b182c24b8439150e132c3c693ad05ca24dc2db845f20a64b6c55183670a0209d477c85bd1ea20f3491e44af971a2c4c51789dc8687182c803432795ce2bc456d8327143a0d0c09588c28687370c5414327892e0c9c51789bc864f08a42a7412196b20d0c0ba81210026000c2578af3171e0c9c3ab8aa70a0627945c7801300060c9c96a87568a072dfc2818af2864f1f6c30f83470a7a0c9c4f28367154e0c5c92d8b98895f000c00985390aca164c2d38757095e2df22d3c7db0c3e0d1c29e832713c60d9c552831724b62e5a2b2c5650b4328fc54f93c311c115963ed861f068e2a7c193831706ce205429ec34705f608a4411453995d6164c578412182422dd2281d0070a062e1c93888e88a07291c5bf830f12ce23440b98145188d05de29b85d724b617cc2db8db2824305d41a18177024209e45be8a45095f287c473430f815649f213cc0db12e50486572812116fa125c5528b970a6e09e2090c30f1536185c090430f892e0c3c30b82790c4a14dc257430f8e5226b455192830226175c1078aa10b6e187c320904306ce0c3c92d44cba00e26b21a1cb5906862de45be83cf96fe164c6fc8a9a86872b940ba8b6d09961fdc13b8343154e0c5c1b483cf24b6083c4f292070452291a1a1c0030ac6164c1a18aa4899705d45728b6d06aa2c645cc9283041e2a9c1e7c31706d23fe43ad925b04de05cc4f289670b6602ac15943cd853a0f3c42f43559bf22a621a1c31706d2185c1a19001068a134c3424177971e05dc31541218242189213bcb170b262c620bac27720c209dc0ba8355169e2b845a5849716a6132c570861b0c162a541e68b510b861b843c1857f08ea0fba265c4971e062d4454a83cd862e20e21abc7db23910d565ac827702ea0d5440b8b6886ab2de424b83551e0614048078b8a86ab2de424b8b89171614ec1aa878125b50d5621092d884ef09dc5a64279862e185c2f9427796d2) (ReplayFast.packedGroup 6 0x18e5868b73021e018c9ea89d680c70b3c0908063021e186c11186ab1e951bae98a925e8d57131c51c91970d56047c6e18427884e22da355c19726ca064c1528b3484470c6409e822300090b3e167810e8c8f186c66b4325989a23da087c063021e0c922cec4e909890c96090860f064a0cae1958b6c898304f443184c50fde12fa1e7c13d14fd0c9609081f18c1e040a087cb0d16e607c43c281f1064a25cc0874325971e23845c08a7d23d107c60f881210c1e401c0318325069e2db429284c7079e2d5c6fe8a94879f048416c83cf024213042c98b748983130424a85ff0c0e1274562880702b617542db863f0c8214042969113201e01e447244c1897e130408f8dc3154d14964b98b7485b3126455641f180c6048451c8319107d018e0318b0c80ef431c3ba82171115018e16c807700c60b541de903b023e07c2213d1e915390ef651e8a0b0b3a227a16ac8c315d20b547e842d980c60b3e30d8cd7024109de6658f2280ef018c090860f027a18d403b81f1932a07c210cc51f162107c630d921726f20baa03bc13d09be1aac43184c50936017422783e880c7018c9b8806300ee07c4167878504ee140416c821910350b662c988e7170a072c3e78b84859f2e0458988e103962e045c78a7d0f9d08d640e83e88433149447441f180c61e140c5c62b16e9043e58c88e923d22e1a07fc24b251503e6102824f0b7e0b74323407780ee018c090834f01fe03e430186070932127424d878509d2056c766822b021e04ec09ac5650223092c9a3410f80c61e14274822b0ac63f5407f81210c1e3a04085863f268a229c7e38fcf206a40045ba40ff8c3e1e14274822a81f3048430780f9026a04ec031807701fe00cc10286eb069e027e134809f04c903fe30792f9265103e60318a210241029e134818b04c9027e07f807c80ef0484031813d0f122882031c1210c1e2db403b89070a22027c08f813502761f741de806300061d5c30f86e30c82029c2c091f307dd029e307824b0aca0b12031c12100ee027c3ee83bd120e144c09a8159027614440bf834f1f7a3b3c7828063161a043c05380cf1ee201f48b48d711f9603e47ed846302223fdc1678fad1f6a03c484441119dca3e242138aa081f30b4c10c40a78a3605fc0f080e51e5e0e1c7da874d01f235c40f88e12813f241c090809f0bfe14a425f409f824201dc1de834f120e044466780a70c82027c7b882dd05b2000c7728fad15062a8c13a89ac8223022c00981110f45027e1de864100ee0484483834f199e029c28985110a3605fc25281e101ca039c11a8003121a180c24e849b03324d1c04f824b00652436072860f09864be48b1884b25122434162801909060fa2486c2650e9a09a211ace831d9e3cbc0af8d85113e22dc0229206814f144c288890d189a08d42ff864105ba0b6430782350c06181c24d8193032e14ac87e80a7041a1e32486cc4d0ec9241e03b83bd05da000c1a78fbd161a2b941b48a98877b048430786350ea201dc1de48f783c2443407248dda2320aa413343bd869e0ef23a8c1b30ea24c1a1dec3bd070501de5b68121027a01fc46e88f702420bb4321800300ed237609088dd00fe04f447bc789046b12fc2958192844701fc09e860f200e08d411193b70fb52376090860f0c6a01fc09e8789120e23dc78088dd0b69241e09e84c30c1e18d422a81968eb71d6c55348f78c72238e98382ea91bb08a419e86010c7e0bac16f80e10b9d235e1a6889a91a30ed419e437186f24dd41cf934f06e207648db85c70c810dc61bc9375073e4d3c0ec85c706e2232623586448b4f438c2d385111173033c24648af83ca03922d3d0e30a26169a454c3791f9104860908b588fbf03e4059450b812a3792090c1212772142a3edc7db0fbd1de63ed87788f971f6c3e544a18fb612823aec7db0eb90f0e3ed83c28dd71f6c37547898fb61e2210ec7db0439226e3ed89448dc71f6c37146a78fb61a9a373c7db0dcd22363ed9110848f1f6c12341b78fb606da1bbc7db06ed213e3ed884e86831f6c1a0482d8fb64262411c7db24ad04263ed810880431f6c01048198fb6479217ac7db05e920563ed8f6490271f6c6e447e98fb63ba23f3c7db1add1f963ed8e0e8fc71f6c7ab47e18fb63d622e3c7db0b8d1f663ed93768f8f1f6c50347a18fb629ea3cbc7db142d1e363ed89a88f071f6c4f547818fb626d223dc7db08f51dce3ed89b28ecb1f6c48347538fb629ba3a7c7db26d51bce3ed8d6287c31f6c1f046d58fb63b12368c7db22011a163ed92448c4b1f6c91346238fb61f9230ac7db225507863ed81e08be71f6c8e345f18fb646d22f3c7db22ed175e3ed91788b4f1f6c88a42f98fb60be22d0c7db202903963ed80e480671f6c01945658fb63ffa285c12123a20c9e98b8b7484f316b4382412184f212042d38121064e168444683cb0a16186c31684c7096504860908279064e15944ae45a7a7e20c9a2d0c32727e216822b2c61b0c162db448680239e6e008a193c8db0aca0c9c2d38967148e036c3a745a7a5fa28e22b2c12104f22db419381c90902169c2a7856511d2044c471456596da15945238b7f0256125c48484b08b4f1f6c28692ea8acb134c97e8eff1481153e3ed861f1e061b5428991c8864f09e4090861122fe2db42a788db16da0c9c4848967024e12c424a8497155a)) (q (ReplayFast.packedGroup 6 0x40349c8828a902b166430b8a8e826b004c2ff81348fdf0f6c18d84248fd703ec15847cfa23209b230bc4c100262052267c61f0b86081c78185130a060b6c2a783828983133c26d84c0899f40042cb8ac0899313240e984c90a7e133c4438a9716c627543e793cf046215b42d786171616211c8408ae28c2f133c44387cf152e185c31083470fd61fbc44547eb8f9e0d1c264853f279e08c43f547cf899e221c54b8a37276a133c4438a37152e0c443e78b650c2e132499a856d0b5e227c585900113aa0ca43e9816d11b1227e8268a37113e229c5aa87e4914f256c194812511b1227e310888ba3a218a2443c7cf099e16645e04847a726206e18c931c899f133c264823109924cd41df8bfd23d51fae2b685af209a1faa401c12700011fbe27380768fd74cd419f805b02851f1611887ea899f2ff426787c51471133e3f787cf0b32133c50c47ef899e1f162648ffd041e1f123f2c9e1177d1f163e293348f9f004c40a84c88f8b0efc8f54789a2ba15fa264c0630b32165c5f6806311ea165c30f80130e0a170c1038f030f1218cc2d5850307ca0b6c3e286e10a9e00942649001156d13262cb9001155e2b4426489428f8b0de40dd862100260d5c2f8846b222613842208deb0f470fbc91190168cf319e403e4789802609e23bbc3c517591d6e427857c8e73180c286873911651d5e602826687b30f64996474d80aa01640cc473d8a7e4a3c1d593468d5708c435541d584de0752390c2fb21651aae009855d035615042a18424848f109412346a7933e28d490e89308d470efc2594613955241722f5c3dd241a38aa2f4c48508fa03922d3cd7d08e2497a143c031050d164e2b286088a4b183c24c86088a430a0c1574425827e1092281c57f0afa11d47ec44f3826e213a26cc05d26dd130646d85971205109e0dd80e4884b04dc01943bd909e1f2a1cac319068e052a193d1fd0b5643ea17ac07f0f11092609e807f049102ae055819484931e2425f407783c61e3c35390e280c7018c30d862f00ed048692c828c80ef092403b80630c36048466b8025161a2dac7a584c70b4e1cf47e841f19c421f6a03bc2490242018c5b681f1161a3d2c263861b19ae4fc45b5807707790b5678182f5040d07c630d8cd705aa2b6a0c5c5171af9044e28c82ea80c72dd40f8818b00c60de4103824916da10940898395064d10960f888a90315008e3078023098e1302193c1131541062e1938b6d024209240c584250f8a109a212ca9b141626b424c8424884f267c4ec84990f250e5652092d513bd0c9e090806316da0c9c1ca8249084e26b498c8aa324e62a52124c24900c5062e031832716da04840c584d9064e109e30b842689b324fc54e88b709b207142818520884f1e14314439595060c9c57486172022230a124c24902410d56124802483e3236c5b681f100c62dd458681c307160d9c089820716dd0c9e0f88b6d00c6044c5728b6f09e6187c2e188b316d1062e307813d0c6a16ac0c541f1953207c4090806316da183c79b8a3925aa275a0f8c95d024204f403f878903e212fa031c8db06aa018c1938dc7147105de1fc8169018d018e1aa817700c624fc45b8a0b024a0e5454191f3208d0e56092903a86ab05dc9eb835484330efc08f934c83b3343c3204177961a08647a58b7303b205dc1938b6d14720e5447481c3024a0e2c194836714e505de5b9806303b22db44ae817711d2070c1c5835986ce3f220eccb0d04323d2c0ec429b8aca12fa0ecc06306b20764213806306b225745b985930c4e184c5b581c720aa0d9c14d85d4884f018c1ac8b8f170229b4213435996e6048416c806316da25741ac8af316fe05cc3ad43c3878618fa1acc5930226189c2f485eb0e422b945b781730d460d64280836705d9109e4b1916d17010e562c98965024a236a10ccb0d024208645b6839509be131c21385a711be070c1c5836720a616dc5c189c504de200c54e8dc71479109e090839509be018c2134395898e0e545b684c70a49086610c837303e1169e0e38a26884f131c4b0873d144d0e565478b9a864f018c4ae421980c6131c09081f109be0d2c19385010432109c1ca851f15d10e561de836907290c9e58692170c360d9c19383bd072b0c4c1c583290e7a06048af432791861dd457442f583764d641c141d996322e1c4b381d920a90aae06791a0846b0bc417e80e483e3131c19341dfa036099a0eccaf316320da455340f9a3221912031c06301f2048411a81d925220de49ba860f03be07c436090e32686144424182f483e3048403180f903e2077e15581d986f2077c0ec9369208e0d8c300832b8ef2190211ac06301f20de49ba88d701f20484307832b0242183c31a85b501f2018c11a82ab85f64a4211ac06303c613a207cc06320c2018c090860f01f2401c11a88470556169c25b8785032a17fc0ef90250c8618fc04883950fca172c11545a78242018c07c88470c1e18d42279328859f1db43f242ab824203e430791208553144c44342358c1e18d411a819708aa167211ac453177d062e27484bf098a126c11a40f98912048430786350b6a018c07c878f03c6169c871839f0a22144c1bd876481f3048403180f90c3e000c263818a81f3183c31a8223027612dc93e878f03c6028415582a90eee0e7c3f28b210a2203e2111c1e30325043e0f1813d0325) (ReplayFast.packedGroup 6 0x274115810f073a0d24101422b864e027491f83a1027a218c11584be874348fc193853d07c90c9e193809d021e0d24415839d889a138a087c09d09ce043c2744327873a02741a3926b0c2201dc8c184690bba0c9c1d0439d813a0d1c993882b01b648fc4a2433988664f448c9409d868e0272182d14b19f108ae24d805d26320fa2113d0171bd50276115809d114e0c1407e83a08407416c813860109760ce204ec22b0406089c19b833f0eb20c6c09f926b084a0e741eb87ef013a16d21cec22704d208ac2208227066e181c25e820306361d64297849d0739089e2208203044e1d64183826b1d7a087c24ec78b0b7d089e101822b093a01743ac822704061d64115849d00ba13cc3c086b18b6a49aa279c4bb06721d643c1888b10f249aa24ec22b040613cc25e8759093913ce11584411052137c10183330a5e0e841ce8251209208c42798cf7000646a493585b5088e250c7c444f38d6213cc11549559246165448e485d87ae1222220c22b10ba4c642208951a06e43ea42ec22b12a22172113c22707b61092101c203045525469eb84e8884b1e0c212494d84ba454c1d0494b9f0a05a475f49459bd6018a2b4c9450ad215ac7e649459f02159c7c5422b845625144a58441068e42e419f494b928a08ac1a3809c928b2514114822b1d7a06cc08281e908fe0b3a4a2c4410455250e76e8fcb17e23f6a310c40b1f2508ae115862101b6139c09a83471fad24fe017801d028524f68ba833e926f184408f8331249524c606780df03d10f66244884d07b1244e23d85b491f700e401b80009163208495b48a7809e01f409f833e911712ec1eb88a690bb12244268781893a12f425f83d7026e1e0445841f587ba1222020c1f50082430a2f6c5af232d10962128338872f45a492092da845708ac263932701b508ae9eb8b75068e08aa1cad0a7199e190a115c39527ae08ac358888a8457139c115823110ba45d400e805b009a10042f68fc2872b0d1c95f8397072a0e721cbc67509c62434796839711f524364858beb038a261247dc3a1206e22ee3c88981074117b66b6840b1f8d0e5681b8980846f157c11b8395067d15361e4854d0bda12aa38bcf030b86140a181c303015e1c5a16ec2dd0c81141e2d6808b0112141c15848098c0234344048640915304340fc45a193da2c7a290c50d1e010f8618f8e92843b00c417f821d0b5a14821ecc3d90b420f82453c7810671136e45488bb114e22a426d8a9885cf083c08f82e6919707144e548718386091a39bc3db0f051196438846511950c0e2d680cf06061cdc15747f184622ae42a085a9203e14f47af80048f371e6c06288fa8f8f1fc42d8855b0c0a1f1a45bc0a101c91f1e9e387c690c30bd44304239846208e2123c95503962632112c7f10b623484112856107c6091a3e7c7cf12262bec59c47818c0e22da167c379059d15c6074857086ef00a41bb43e187b20f8211cc78100fe08e23e1c3af0f851cb6082872c91df00bc51843d98a820f62404c35d10111e5e24d88ee8a0b06a4282425b8b5e096a1bbc01b06ed0b260b782c88f271e5c3c94907a2464bca475d30721491f3e4a8887d039626221cac05b22e9080e1a38795027e0e5417d88eb04061f3a3c0c07f0f01098e12682f104c5240e2d980a5132523de7f38fef0816364247ac0a905670ad415982f1051d23ae0a5822904c6446403e8799019e1cda2d3d25f0b4e10c2474c6071559239e1d883ed80b60fb2472c1e10325237e1e483c711d5164e30f85928f9f08a43e7879891af18241d884b91ebd234e781837b0be11b862e1861f1e061b842814593909e164a14dc21f045e0cd414d45258c3e205428684e706320534037852517fe213a468c60711de22da461c4250ea60cfa184c3190c2245ac184822f000922de18d842502fa1e0a176c381156a0bb23b8c7710c8522a609a8df889e7187c24e83470c22410c19c8609045e13ca24ec3470c0e127424d88b0914f04d43154849822e4e52106c24b041910fe22c81fc847304f442484c3047210fa44fc34700ed1d363a682a72431222e1a3878a910f213c29246a98d52056a3c5c61f08b21e2a106c2830419205630f88d290070de417645eb8b5e17aa3f0c46b08da18fa3dec5d70c7d1d5e2d685e4862b0bfc2d683151fee08a43ab47ab89fa13ec3038ab487370c1c136826b0fea0b6c1cd470b8f2608bc10f870a8f270cdc19f81390f051c2e44987830671130618d88d0826b04d42c684c10e162dca09ac13509822dba3b9caa90fc11ce604a88028e17130491f80628d4f183c38544c18b22166409a8bf3247e13021b8c30106e118a61e287aa8c2f16dc2d144c98bfa1ce209ac13503a61ef209ac6170992018c09a87930462205209ac617002613240318135261a14fc3078629098e187c3b983190d4e182425c904b26691a9e25f8acd0d4e00123b9c4c90c2e04d43b98062887f089c2b241358c2e13240318ea1026a2a8c4d6893f087e2a5240ac0130f024cd2353c49d0b4104d630b84c9108e018c750853f266a0efc1f183db026a1a9a3c9c8150f26185c423c20f108d1e4e30b84c900c614fc99a83e307b628e409ac1350f2510fe04a843f0836108492f8a9a908f481c51c48158c2e2a623dec0630c2f185c2cc87bd10291dce29f801304621aac1f183db0ee61e0c212824b041a))) (q (q (ReplayFast.packedGroup 6 0x139c2f7435983ce07f214dc29b06b225ea14dc29b17ee2f245d18af7139210840b984f686b3261414dc1270002259c04a853082370d2c2ab827702360a6a0f8c02d03e10a6e03f84db069609dc14d8bef01660d6412f81eb166625145d2852b13090d6626d834b00fe2ccc4c28ba5128a07ac1ac89f907ce02546f3854b1bbd0d661a5807f03d60d62295c9f9012a000465881611b690d662748785203629e214dc2770536046e0ad811b0e850a6e26d834b04ee02cc295821f045e097c031829b04e2004c3ed8cf706b10a6e13b852b053614bc262429b8e7614bc14d452b84ee02cc1a584db00fe0cf4439887f0c0233dc03183690a560d661ac80930822406c959452ba03609c21b4c52b0ee10d664cc858b132d0a2e0498411256509de91f8102835725e45a44103820606ac1a584db121606de26d834b066201fc1da8b33263a26a45fc41ab80fe136c1a580b3020606ac13b817717f20a2c0e181b712e90a2e497899b1332214c4cb4277924623c448f88fd122e24720dbc359113d06b61b489be83570d2c26d8103016601fc11880050e4605dc0d58bf9128a25d20d5c10302cd05de4e88957163a1ce45924167846206ac1df84db06960cf44748bc301b62112081c61102061db409f813706620cd403f861102ce053440c81b7097212ec30489ad0911059e26d834b0eda04fc09b912306620cd408f80b300fe18440b380130d56206425d83db11ae169c4b38bf90e462ccc4c180b3035a18dc1458349227a099c13b8ff702ed0a2e28883930d0a42e4145416797f2047c0b3898312d5059e16c89950e46047c4b3897305ca20640db84bb11ae06b431d87df06921f547dd81671e4926be44e88f1110a4cf448c49ada39606b22bbc997168630042bb8b04935325d44d1c1c313091e4e900850d0f251db63b686b08fbf06f44ba458797de161c5fa40b3a5ae1f7c36680b3016a099c067801b049d267e8148770932b27444ab8b1d166e2b7c0b980951ba9216e2db85d48edb08c40d580052712180439b80d50eda0762145c1e71cd6047c14581fd12cd0a2e1c980f9051614ac42d478b8f16337c73985371835264e1f284e701b63a246bd890b02d6058479a815d1da9258686f89608f271e4c8f1498da01a41b4320498991aa231e48c888512be415237ecbf71df2155437e48c182b621ae8e891a28e47231c44e88c111aa4204490403581aa035c3a287230fa21dac434886b0b9e00d2257c4e7095d25264a38305831a2514182494792923a944a348e192ae2b7c59b88e120bd25ae4b589d09307260c44fd237113e0e2a4c3d2371307260c4ba4963933a2c1c49189631691260e4a2895e92f32d0c5a28b1d122e2c924bac38b0fa626fc1b489ba92e71d1439187b90fa215dc421496b92ae2c744708f4e92cf27444df889d125e15dc4fe49638aee300a4b0d0c90c85257e46383691181227e44f889c92b7145c27c47138e26392468b81611d5124b63728e588ec30ec449641ad835a03843b049598456018a4aac3c5079225aa4a6c02b07d637c2495c1cb038624aa4a2c1cb0386263a4a1c4db15f9246e93084b307962e9a470c8d50e9a255a45dc58f0ba91d9e26d8bee8a8f09843b3420d8a8e0832458cbd913de2bdc55d90811649229e39f838a913f070c4974893824e27ba445c74d253e263a14ec095053921e689e826690c717fc2614845a1ee12aa415c24b04cd0fe61fc8161018d111e4158004873b18d4294844709fd09de1ce8f11053209da384c70911090c160e3891884e309c41828cdc907b1f3c1c58b42905708a4825477789d20922314c2311572181419d404f890e013a265c8d9099623822c8c7590eee164431448299d2209a239bc3e30e6d1bae422833a8aa7154c3754821983228147fd8b428fef2c1413a8a048f274cbc94c8d7c8f171e2c57a449d9fae3cbc0b38ece884b09a404f849d08491e2e58e8ab113d242045d9478189b62cca3bbc5910b2e2f423acc7590eee2f52327d23917ed12c687b84b084d309b432782688eef0f141e48bae8eb30f1c1e48ba28e9b07140e18b3e8e930bfc2d68c488e1324640e388d48b07160c4aa45df8b3e1fda2ccc31902961c222c1c5990b2e246a2afc53112dd155e26d890a8aa714a46be454399ee4bba298caf5174e15dc58e44f38c0e1fbc25e449d819e093a226d0f7095911066078bcf1752301c48b8c08884b013c03e804d067d0fa635d82ac87b31ddc5e943d7940a165450443498a62041c8c1846b09190d1e25d9012864f13bc6c642718e9205ac138411d8bca1214896811c845737ac41092cd1161080e04992b30816160c0008203030638e2101ce4f08163942087c5df13de134444e409d9e724b4c6bf407f813a0d1c03f894d067d02761a3807f013a04e485c855700f901fe04e822b021e0d24101807f09c6078c0c9809d0456043c101834900fe138c09c83492166078c8a78859032901fe03f888b1055080e04e810f0692080c19390b303c60cfc3a68bbe864f027409c810f04060d2485981e3229e486c0ca4203813a043c1a4822b09c6080c415410f821e08ae993822b064e113c935439d9b7a154c6f2422b873a0274115834700ee157c3ac8793005e0f621d0c55d0356150c2a08892873b027444f809d107a036c1158347117611a44a24327813a227c244822b864e) (ReplayFast.packedGroup 6 0x1dac40687bf108500d601a804f014e4fc408f84db23a20a8c8e8811f000a136c03f8231046e044c5998967273614ac1df84b311f9029e0278035000a0dcc09f912300fe07ac00284db014e02dc114814b06360c0c4858bf91666161c4a2849d098e149c6048555181902de08f8b3312ce14ac48540a780fe136c08f8973000a13a4279890b02962ccc2958966809f00d402793f109b647444858985178643dc761404f800a00d41b980050f2a01fc0f584db166627e44858985128a2e9404a804f25ae376a027c33b0c0e288201ac00506e6136c01a800500fe013c08f83b50c6e08a407c893c809f01fc26d8035000a1e5478b829a806b013c08f803500fe018c26d80050852242c2bb855f078e029c107809c814f01fc26d804f023e00d40028429035620944858967166639ac053913d0852047c2af857712e6448c031816907261dc42898356814f018c21485ff227a047c2af8577224605a4414852f0979013e053822f043e00d426d8005085206ac485807f009e02dc26184c50fb617fc1b4926515a502de002804f09b6242c710815b15a614bc05b40a7800a0cec37586010636029a0d5c005035608a40a58795027e09a20d5c005085200d426d807f00c6000c3c58820814f040c0534035800a08c401a81ab0c52404c9cd41ab806a00148fc8113823e136c36f81aa806b08c436f800509b6192c01a8629157208cc09b8837103100d636f800509b601fc01a811f026e04fc4b9881923ae181c3f785430f0500d611886df000a136c03f861106762b3437586070c0210d439b8121097e0da401a40cd819a03440894269863610920f3c3b50a1a04640a180f9809a09a206ac8c7128a0e42059c947118e1d341c84069871625d43e44035819203541868034800b0d2c26d861100d2001408f8335066204f409c80f9029a02cc0f3827705ba46dc1b283bb05061f2a16ed1d117de246c5e14277816601a401280f883cf1f1c01240b380d2001409e83350696136c30881e70f8e3cdc05941e783ce184403480f9000a04f41a584db04ee14e45f742778d62079e07c8069000a04f43f881e70a1a46dc3d884fb1dbe22ca0f3c069000a03e409e87f1023e0d2c26d81ab81b62fe42268bc917b22e8c9d78bd681f301a4002813d066a0d2c26d807f01f21f1c0f38825035503e60348005027a0cd408f834b09b601fc0f391d109ca09dc26680f905472fbc5d28bcd178506ae8e8890b035647a422040f9a3a2136c03f83a1247e0efc5fc8723096603e459281cb179d09de1a58069000a04f40f3824fa3a2136c08f819683cf01a4002813d069601fc0f383e70a1a16243b84225899204f455c84ae83cf01a4002813d023e0d2c26d80db032f11345e140f992ea2cca002c069000a08a419e831b0c02184431a810311ba065a002c069000a01fc07c92f3189a0d2c26d81e7041e087c118822f04be0cbc5f784a10f5a256c01186bd118223c429888fc83cf01a4002807f01f20cf4303811b92b64d9207cc00501f223a419e40f980d200142868bff189a0d2c10f8231045e097c25084ff1046480407c409d8aa248e429a8c1a80470d2c3bb400586960274002823104be008c07cc4e700c60f9467b822a804701a404e80050462184431a834b09b616d40118bee813b01a404e822f27290276034807f067a18044cf819280d301a418a8489013a093c1988069062a08a41a580f9095e1bc4723850d23c644f43dd8467006208d40a9826681f3192c18a822900fe154c260893f02361eec38e409d80d20c542448069062a0d2c26d82250166093c19880690452184431a809d07c20d940a982a310f1027603f806904520c5412784db0696047c4b980f9044a448c308800300c609dc2af857703ce0f1c13083490976027213bc8f1123e39cc48e41e780d208a412781e7048a1e620f3cff710f103e61c981e701ee173c07c85130d0a039415680fd0ff90896034824f066208a430885b11c76089480f85fd00b64652059c4e70165093e0348315069601a4114800509b60cf418e815b0c0a38ec18d860100fe046c0f58bf90b0e0764138890a83b320242a3411b85ae151c081826705e207641c180e10a26215a081c24f0b7e0b72059c00300c60f9406d87591fc901a608d833506620fb403484c1263901a603483ed02360cc419a811f09b60d2c13b8103016601fc27b873900fe136c1a58b33066a07ac4c28ba5128a2fbc4fc80950c76487227bd1970a1a478c89e85e30f76099c018815280d301fc08d833506620fb40a683651fee01a426d834b04ee02cc27b931c8c77375c2a58de689ef00c421a80631d2213dc44e88f1123e247444280950b16201227bcb33174a2fbc1e3898503862284799406986ca079c1b0861500d2099a1f6c11b066a047c26d834b04ee02cc03f863b0e8624fc27b83ed23a22fbc38688f1179a23f23a1c11f0932497c2d383ad155a2fbc3868739935e2352386cba50d5707ac5998985128a27e404a8de71bbe152c6eb463b8236047c1a584db00fe18de2ab8b3312ce157c4c281c31e9d14ae2af8985128a3d3a0b4c3c7130a070c04a8db51962377c0b484bb1bc9046e295811a8a633b6c490452b86321c3208dc4db069602cc03f811b053613dc8e884e503d626240bbc177174a26144a28de51caa0254449429b8536155a27bc35907cf)) (q (ReplayFast.packedGroup 6 0xb841c64069a3a2018c476854c805701b43bb8023009e387c015806d00d208a40a58e5f0636497c461872f0f6901a6027806d016e18440278499000a187c090807f09b6008c70f802b00da2fbc08f8137027e497c04e831b06661e0c3d0872f174a39ac3558738809f01fc26d806d000a0b545fc802300d22fdc5e18197023e0cfc118804e80d301b4002807f05aa1ddc03f84db00d22ccc0118795023e052c18d822909b601b405385b30566023c1828984814f136c03681770046052c30387950452001430f806d00fe1844053824d07d2033412040a784520992036c4db00fe2ccc03684db0e522fdc4a18ac9210227e204ec005109e187c30885930c12087c07f406d800a008c26d806d04521e540e9811f013a10fc4d88bef1786076c258409d89b6008c036814b11d201fc00286e103a61e5408f823312c6018c2ca809d078e3be45fb409d8abe23c2036c07f000a1b8401184db0c2210fc01a86350b6a08c499a8239067e0efc08f8200806b136c03f80050dc201a2015c0050462475c39b93348047136c01a80230a7a00140158bf70eee2f0c5fc87c5009f2fbc9278062805700d4011800508b200ac04e806d009e18146268f6911c90276273881480db00d403f84db0046184431a85b30056013c19e820f116200143e280b50c9e00143e283c900c5013e03f84db004600d43088635005616cc458811f01b61132015c6110c6a001430f807f027a2184124845506d20662011c035000a136c03f802b009e181c198832f0046046c5e18ba523a243dc255930b077e4cd45f7404f805600d4002861f09b618440278229107e0cf48e88bc3023e04e409980a7109e492a027c02b006a001430f807f0c22013c483937100da0cf43d6821f045e0ef2036c4db006a00ac011807f23a22f0c9b880050c3e0d0449b404f89b600ac01a80050c3e013c5e1806d17de093c19e820f03b6193a036c0050c2208c429f9335278e21243b0404f89b600d4002861f0c220bd411c886123b618245f783bf041e14cc2a8402b806a001430f807f08b200ac3028331189a064c47287710b9a0442015c07f09b6001437080350c22013c114883f067a04cc0158837068100ae22c861f03fa1824251802b076e01b478093d907321612036c4590c3e17343b2851311c5013e03f80050dc200d430886350b6a08c499a804f06624ef2027c03500fe001437086110c6a16d411c8231266a14fc30f833d278e21241128760806b001426d807f00da181418d8331065e013c06a80b3013a16cc3be88d1006a1cbc47a8782816701fc26d804f000a01b430280d50166074c5f78bf91666231c4c2817106ce001430f8641000a074c2db8a2900c5035630f8f03040e170c07c40b38d6201fc26d804f000a1c3c04e404f800a136c03f86e1009e1ca4034404f80fe0014370806d065e0cc418d84db009e01a40ec80b301a9044630f93d901f30e642be40d58226264a059c06d06360cbc03f84db000a1b8402780691012116419886070c3e130c47180630e76144c11a82ad237a033c1c193d90b6e02cc5f7404f800a01b4474832f0662136c0e99335009e1cdc0b3406d800a187c03f806d1e06081c2e183990a0501b603684db00fe0354114809c81ab01fc26d806d01f202742d9833d023e035459940f9891201b626d800500fe1b84036822900d101b626d806d0e5206aa059c8ed0baa2fe2036c00508b207f426d80050166184430f833d00da24fc473845901f210c408980db11423f8a07cc0050c3e01b403f84db00d20cf41da82d709b62fe400282450a521e6478082e1267d01b6308800500fe136c034833d023e187c16c8e5f00da25cc427859300620442059c0050c3e136c03f861103a61c3c3e2853f266a1c8c30483b1067a06dc2d387c2800b4fc4002861122fe001439480b301f208dc26d8005002a2fba07cc0f90c22079a134c89f114d03e603f826909b608dc07c42698166001418c814d06ca4c741428fc9070211ea0cbd1d1032d08de953800481670014308900709b6001429e8bf9016627e2119c5771239080625888b081f3000c0f5890d046502ce5fa8afd04fa2fda01ac1eb0166047c07c803481ab080406a423389d21e147a240b391c202cc100c94905c22fa20f3d007000906ae03f806882ef0b8406a40f9a3a213944638bc3128a1adc4c2406997f22ccc034889f1346257a04ecbf913f2261c599403592ae23540938b24800b03e426d8005013a0c640a58201046200d41e786110c6a2fbc29c85b4813b00d4002809d0f2a04e40a5822904d105a67d585ce813b03e404e40a780fe4dc204ec03509b605a4118822f272a04f4546820f07ca036c08984e71f6202740534169800a00d419b8601067e04e418d8103013d00d601a80050b31044e3ac890881f300141b940b59686305c5828ad721022812053c7f7182d00d69f880a7000a136c03f80b5006a4744272811301f208a43a4411389ca474426d800500fe2fe407c823717de161c37e40f983d6047c735873912d627e44c28ba5128a142a01ac0a7006a02d424c85a7006204dc09f925f0f424ca205ac0a7006a00142868e4702320b6449f875303cd029e9f8807f000a1e5401a84db014e07ac05b91d109ca242c0bb86cd016a006446040b789d24812053c03500fe0d642f7879309cd013e43487450f72) (ReplayFast.packedGroup 6 0x3de42b386f480df01c478a807f031e3984639852f224218d47c2806f02de34f4025921b04c901fe0388f1505da446469e80f703d214bc7c2894b02de01fc73040f7a23234f40308ff31efe01c478a819b036a06cc0d88efb1f0e3df475f808302c2398483280f71ef210e422480f1057a3e0c1d3845d0cda0afa03fc053031e203c03f9040860b39840b0815d1d7d057e7c2894b02de449c730415782ae3afa038c0711a7a0c1475f815f227a3982182c0711a7a0bb496f815a813f014404f825d13490c0e13b8f82828f00140a3407180e206f40b58e6122461712180c19d1df50bd62088f8885e3105c7c442ed8202041c13542e38c364b6c8c0864085bb315c31a4247848e1d0216cc62506550b5e080849085ab070c162d04f03190ace09b838a85530d9c32186410a0216dc29183870bb104de0de813685470a041584007888a406400384891d220f947108fa124150a6e26d875e850700dc01f8cdc84ff012c13cc8590c6909de1d3843b057e198404c426988d6109a127c4b507d509361fc81db83b624b2125c01b13e508960028a6a810b02148c3420b87e2082c12b825d0ad23dac7c490831fb5082e6b985671ae107561278a99044a2c341318b6d049a2dbc1348ae503aa275c1058b731a7e16dc5b8853b0b79082e1128b0d041641845ba420b849a09e45b741d584960894586826904c62db43ee827706fa0dec0ea8b7306021fa410585c683ab09345b78b710a760894586826316da16e40ea85a2841716c410587ea84ef08947598b0c84d309a45b98225161a09345b787dd04ee226c5ba82798b1a37e213bc225161a0d341254269844a2c341bc87dd04d249748a28ea7020a171a134c26316da089458685a906f221940d7828906c508961318b6d247e09345b78b7304d21f045ba861b044a2a6446d8dc712ba009466b93c316b1089613489d716e22b9413a822484d3098c5b685b11532236c9e1919716b1098e2a48062849f001451c424d80c62a64126853f0ab616bc00284db16ea187431693350c62236c0e98a391532371c9de895c849b0014423424b89b62dd2123c247038a21c459e42498dc6130a122c005069d08be1178409082e347211cc5fb06c908de87e8d5e80ab015489b8634846b00e4726416da1221b2423082e318c101be87e806e825329e43838235025205b467042358e0e1dbc6664233a53e2402118d05307324b6a117cf310822346a114c5e11025089e7d387ba844b2a647fc8ae4843f447c4c0421d85a2414a10cc72d078502e6201840101a202e2106c46d25b508060168019047505a60b492da83ff1d7c0a2879c83cf0a5c7cf41e3838625fa0eed29f0a4d076e00086e5053239920ecd07f033106de06580ba835724bc092889c832f032c3cb413b82762074261417780aa445a0b8d03122ba115a0b3c12d0065016602c823a829b005c4a6414b81161da209ec2550af904de9d3903a816704d40028137027a04dc0a58df901662aca0a5cdf9128221bc269862a827f3a44944413d8c5643ac10c89648273237c26541379422189a05ac1010919007e00f80b5073d04ce243847f059e1914296839e825b00a410e4121893622b208dc00505890446469820681ff00140ff40f98c161fb206ac5cf1a1e11cc23c91e0819b469c31f40b783c63a8a05ac1dd115d02ce0968964814f14bc79740a1814224e204ec851040901e623688c880df09fc9ca406da4b20b5a034c37b1ee100d601a8970809f18143ae4035892e25f2011c0df01c20df41544005a7e2001430f8023063205343088035009e0d0409c8a5900d20d843e5837f043e08340128a75087d01a63088023000a187c18c8035029a013c1a08609026604f43b084a31f4e01a489c806d04f21222036ca590c3e1164403876480d3008c012861100460c64002861f14b205342a78635100e01a4118891280d3008c18c80050c3e201c3088635029a153c52c93351225013e011814d000a01e413c8035009e001430f806900de01e40368023014e0c64114893f0912027448180530fb222f4311406d800a074c30f806900d9029e1c08fc8813b12242d991a5056a10ac3c84079800a187c01a804f00d20ed440d802280df0014292802280d3008c18c814d000a01bc09b8886809f00d408f84db009e01a40cb406d8046001430f830880d3008c18c803506ca013c1da80050c22187c49f902b0c124c74140814b045214fc891814d0ac6136c22c872905da239c11a80e501ce10dc27380db00c60fbc0898fdd1ede3b547838fe31f72116c0d2808325763e3412c8226809f00d4002861f00460c640a68611026e04fc2c9824b009e170c3ad404f89b618440028023029a0c6401a813f026e164c10f820d06ca0a148cf84b9266a013c03f824b04de187c3ad85b700d20d9c134883d138a2d1a034cfc90045013e2a7863505da244a01ac0230632111a015c5950a99008e002869109b601fc0028023006a01b402793710e16151406a801d0c22187c01887cb005647445e18079023e0ccc04e806917dd027600286a3266901e603f84db004600d40368bf7009e4dc4385849f00562f0c8fc833f17de083c76d8ba5085a13fc031850111562faa01ac02b000a187c036802309b601fc30880350452052c3ca860709ca07ac8ba912300a60134131807907d2221446a891912be)))) (q (q (q (ReplayFast.packedGroup 6 0x11248188f81081e02c40bf806f2306426a058c0371cc200647f984db1efe12a409092108023004403b84491bed0046008801d2751004694c8f7f08e200dc7308efb021a01dc6fb8f8500320bb4057817f229219dc34580111e2a10cc47784ed02f606940ab4011806e39847c28efb021a00648a4867b002206e407b40779df601dc78a80b11f0e00dc73081871f0a04340ce80f70372004433d850f02323dfc34b90190d1a2152008c699002101de7c2808d006e398400c81431a7a03a48188f81081e1c9c77d8185059201dc08a8f7e82873e1401b8e610032050c7bf8f890952409c262813511f902c620d8193006e39847c2801901d6068c0c3851d03a2050c34c8f7f215a484405841939a7a03a40c7cf831f0a00dc7308d3d0032063c22284c51efe105425488d8831f14047c280371cc234f401c801900e6195436490910e4a3afc3958f7f24223e0481093dd09f1060e208915d1f0105be1d683c1204105b622280810c923c5203bc0371cc2061408686550cae1a2c331817b006e39840c282ed0352069c7c38f7d08e21b5430a8076828f11240a38df70cca199c33d869b1df603ac01b8e61030e05b400c8c5b106905b600c851b0a5207440d18f8681033e040de80371cc2006477d810d030206740408d3d007203bc0b686990d2e1964346807502f604546fd416d837a3e040408d3d01de00dc7308efb033a0604233801905da43d40e840819df6119c01b82ed23be122c7c380811bee012c0c980ae823300dc7308181021a00647c28119229234f40afc1431efd051e01b8e6108721124041ccef1bed0046176882d08ce00dc730868f224a00447bc86d105a21702008c0371cc204340ce868f02f613b4176882d028e3e2c00890451f0100460ce808300ce118c008414780320b4c16f8f7901323df20a1c3ad00a2209a08cc0371cc203bc89482c91f0e3dfc8b190191f0213b4207850881ef067401b8e61021a3afc07b8d3d01de1c64164868f1efe05ec08ac4ed203103de01b8ebf1cc2043400c901b1efe452433b9091198902c68188f80813303cc8874081806e398401f808108c2019c28d8019021a06a40c2806f1f0a14bc78a80eb04f6459c842869705220adc346817b224a13b41a88273086a0a1c7ba406f806e398408684610032141427690191efe018e90890752291010e02d8f84806f010c7bf80371f0a075402dc4131f11012601e8154808700dc7c28043003245747c08ff31bee1cac7c1901b02de34f201bc04900de00dc7bf805b09760eac8998f5f0b5e05c201bc2ed00c6439c69e806f1bee00dc074852f0a523c547c380991f063bec056c18304ed0266818804880df0bb40218c73015a401c120404980923dfc0218ff31bee12ec02d80630a523e1c2978f1500320d1c0a184451df604647c1818309de21ea024c0630a5e3c542948f8705da439c69e80ef1f020064205803d00ea19540b6806e8087010c6fb8c73224202647bf80431bee063c78a8efb033a014c0bf806305da31cc05882790522146c00c8c731ef203cc0e886990d3e08dc31a8f4d054a01247ba8f8903ee453204cc0431bee063c78a8efb033a014c0bf80630132030e80d8d3c8133146c00c8c7301de074434c865901323d3474782791ef102662288c73046d01de7ba85711ef1010e1dc80431efe05fc0318efb02be00640d2852d1f0e44ec340868d03ae13b427790191f05010e02180e901d634f485c8f148087018c0218f8501323afc89e817f0a36006469e852f1e2a01dc0cf409980863e14031817f0a360064176811521be3e1c8738d3d0a5e3c540d181d100ef03dc34c4043898e010c75f80771a7a1aa40a340779df6018c28d8019082a1c9c32d869b04f6449c78a404380c6131c03b804302fe06cc3678667018602647c0843908762f2c7c141b3803206ca061c3a5080e010c28d801918e648441fb83f323ee3e1c2b180c308c63e0c2968f8b1e2a067c8b386970522198c00480991ef210e414a87351ee9054623c80e4801f1b2484883f3001e05420afd1271d7d051e08a804d028d03de32c909d1f11018e07b80630cea3e1207bc06309c501be8918ebe80c70bb4031806f1efe456424589cf08da03dc96d84e881ef3e0407b8f8482431b6c26e406f80c60bb48ac84bb091611b47c490270afe15a409a8bf480c701bc0318f8122ba31cc25e85ff0c0e1d1a031c06f02423e14031815f1efd018e0378f8507ba406c69e840f00c507a636781b3a066066e89d8efa82df103c0b1d0e90e4d01be21c84a5003244f425d8d3d1efe00f403781631f0237ec44186c70cbe1c9c03a8df701e241947bc416388d24c644c0406f9efe44f469e806f1e29057e80b8f8101ef101c0ea4071881a3e22037c2f101de00f400c80750cae1a7444183d11f020e8c80b401980e23c5400c8d3d02be01c478a82ed0a5e01bc0f48c7306de45fc554406f82fe01c478a852f003231cc07b8efb24863dfc960806f1bee006469e803701d20bb481184911f0e119c18140f780e23c5400c83051a7900660388f152036006489e807f8a5e01fc2ce84ea80ff14bc271886320b500667c280711e2a0bb489e807d1cc200640b1815680df01bc2298c730c6901be03780711e2a01fc0c78e6105da31cc88c8d3d02de00e47c286ef1f02122c244846708da460c7c18f8b1f12) (ReplayFast.packedGroup 6 0x48fc39485070f56010c02482ff0bf6141c2d582b106be02942f385e48097010c2d5842b0c6a17ec55a836106ca12143124049850217a2021c04317fe204427f85f9093e0124054816680931eac2d59183054617a2021c00501b900fe0ca82bb01f600fa01cd119032900de07580ed1e49006629f855922aa1ab2008c031003a08ea007c50d11660b7c321400d83aa003c7bf800d05e234f2007d15d001d00360068f15006e0044897807e8023003c8ae80371cc23e147bf84a91f12409c20984c5026a2d9a007c00d1e2a057400780111f063e0400c86810dae0bbc01c8f8709de3bea01ccebf00321a0434386a50d1a003478a82ed036a00e43bc8f750086012431e8f7d1df60b0c1c281a506a60dd2021c17f1df6003478a81b505da1de47ba80371cc2042c8be863d1ef900e67c080111f060ea422d8ebf0072010c1fd4049801a1afc78a40199d7e00640cd4039803207a2007c0371cc23afc08580111f063e0422d800d1e2a00641768c730872003c7bf843b1bee022401c8dfb00de3e1c235852d0be2123c02a931a807300343388f14801f3e0400780391bed011e29689ce8073003478a8039225e34f201cc0111f06006417a8162801f3afc21c80111f063e0422d800d1e2a00dc730801918e63bec0d280471ef2406c69e803901e2003c7c2852f25821222007c40f00ea003c32a404780ae09e201fc45300f64822006c04700223e0c01f8f7f074e003401b8e611df613bc38f86930db20afc21d83c51bee14240254047806e398401f8f7f008e00340088f8300323bec086818109de0124097404ba23234f2024c82f0e3d010e2b48f88807f00fc80d8d3d03063e2201fcefb001a00447c180371cc213bc28480c2801b00447c18f87001a116c7c0803f22c63dfa01fcf8700c600447c1800d08b63e0401f8f85006e39840218d3d0072055432b869d09520e9c1e8841d0a123bea021cf8700c600447c1800d08b63e048b18f7f008606e480b802f02b1010e01b8e611f0a12a40088f8300323afc0859119009237da01fcf8522c6016c7bf400d80c63e140068f87007e01c47bf403f80c63e1402d800d801a3e2c03b8f7d0342018c7c280111f06021c01b8e61008634f401c80ef02aa012c32b865b057a0b1c331869b1ef200fc6fb8efb0542060416489e11efd010e03b8f7d00c63e140088f83006e3984030806700860af47bc825d1e9a3bec086818120363e247bf854b074e143c1ea86c70cf9019e0318f8700ce3e047c280371cc2458c80b8f7f24d212a43eb406198e603ac0798df704fe3de2021c00d1f1601dc7be80371cc2010c0c08efa808706840088f83010e1ba434a8019210a026428d81231ef100fe0d080371cc200640c390b70132073c1488f79070a0022006c0771efa06840318f851f0e00447c18087006e398400c85b7059600347bf80431bee00fc07581870102012c8b18f8100ce0ea43e691bf04161a5404c8f78809701840254081801a3dfc0318f851f0e01c68b180711f01012e8338154808700347bf8f8705da31cc23589e100f618d2006c0631f0a00dc73083bf0952003402184c50fad010e0318042809310ec38a400d80c63e1402d80111f06021c0318f8500ee3df40d082cb009234f401b8e6109520efc00680eb01e637dc7bc804b10b23e2412e8f4d0ac213140f7400d80223e0c04381a10596012469e83a7006e39842548047003219bc86d91bf0cf61b1485a869507a210e421d8df70096361c07a817f052202648a48f79001a493406c8f748093018420a80ef20ce012203bc0631f0a3e1c0088f83006e398417681bb08d618947ba80771efe011c25483a7010234f4030841501de012432b86590d3a0f4421d8df70112179c7c583010109020601b8e6100c63e1403b8f7f09523e1c0088f83003202047c58dd31bee10ec38a810d1df5020603b8f8703760bb4235862500c63dd40088f830b3e00dc7308f851efe12a47c48413098a2d8a03bcf8703760bb423586251eea018c7c280111f06458c7c083a91f12004c20685e70bae3e2c40f8e270ad23de490f85d31aad018e0408f8700c63e0404180771efd020e7c382ed0102018c7c0809f05ea34f2040cf87006e398400c82ed010202bc69e803901de01d432b866308d614a4245843908a2020a057c2ed013e02060088f8300c63e041d4845b1efe02bc1fa8529010203bc0798f790246082a040c46b00223e0c0318f8108b60ea47bf852901021a5c34080371cc2019c043801905da0c0486d82b701623afc085814f017602241348f7d1df60db486040bb85da11ac0088529091612442d58456816306e47a940af80223e0c0318f8107521b2c29480818d3a00dc730804705da11ac245843904c60f4a031c03708ea14a41fe916901761fec2704011a062018c78a8011028e0202031c0370022018c03f407788123e22037cc610d121b4c8b94063802240c4233816c802300dc03b8df700de012c03180111efe112c0b74011815e05fc03183b308de3bec0088f87035200dc730810d00ee37dc7c28019229219dc345817b09da112421740af80ee37dc037804b05da02ba031c0771bee01bc02582ed00c602be22480ae80c700447c38f851f0201bc01b8e611df6043400c817f00c6057a037c0111f0e3bec03b8df71f0a106c1768c731a7a063c0788f7908ce)) (q (ReplayFast.packedGroup 6 0x33dc2b1857918f20b7463188a9190104360d98633206206d40b8838f202e00bc047913905420a9c01d860f003a18440a483a319ee158c0ed8c7d18a6317c2bc810d03f231d2047c1b30c6606d40b8808f038d076e0d98633036a05c41c790311932023c306860b193e076c7ce8c9d038e31f417f85de83b706cc67b85f70bea15f20dac60d0c1e0f940da41d79916114461f41bd8c163dca0d9c1d50c16183c0d98ca3081e06f20d9c60f03aa182c20c841109ce3282018c1d50c1a17dc2fa860f0c220a44018801104ba4c24128934708020182018c291006206b40d9915d038e30c40ea860b0c1e30e40e8c413039f139c61b41c7836645740da41b9883243720dac1d50c16183c06d84e7007b326c20b8ca6807700f401d8c6a836706b40ea81b313c20186030805f836a017c61941b58812104461841b3988a31042088c20835b095c13081ad0bea17dc2c0860d0c1606e464941ad820e19e2018c1ad052206d40e381d50c1a17dc2fa860b0c1e00c40d98c97082e104c6198ca104ae13842c08003090216420e3c1b5194600c6166901700620a220dec4e7194d06d60ea81b50822102c0d98c9c836b06d40ddcc39036f098464941b583aa103420483f1011e18342fb85f50c16183c3088107036630c46358c9b04ae1384873852f0b0231d4629819918ca15ac0c386a083670b343078377051106b604781d50c1a17dc2fa860b0c1e18cc0d683e502e206cc0da8411036e095c2c081b9800604d45fa85e109a906de6168297185106b604781d50c6606b40db8171036610240da41b78c1a182c3078113026a06d66388297190106ce636829718fd06b6635829718f9069e306860b000502a60548417034d02a60548c3102d6314a0d4cc2b186615bc61d41a7984a219c61341a58ef62c7a0d0c3130652431c08f820f04fa2fd42b693350b5e4ef20cfc10104cd067630d84db000a29ac30d84db1592186c26d80eb001e28b430f81a117e9051e26d8bc281d7051c07591ce828f186c0a38bf70c36187c5fa85b9117607520a3c19f0c3617d40a3917f17b5051e0ce81a50c36051a0cfc19f034b186c56441a381b24d9a0cfc19d0622186c30f8bf501d617f45e18ba503460efc1e58bef033e129c2ae820f14c5068e30d92a912150686188819f90722fda0cec61b044903ae30d91d0813b027408140d986f24dd407581e517f64d54320871b01b103ae753837901d619143f3875481d703ac0128371091103ae1bc937501d5066e5fc89f9119e2fba006c56f0019064e7f88ff509de3c320c7d35b0c8505761bc8363252205743f34127914a24cc0938a4880ef01dc19641858bca1ef43204183920a0614596800514ca060c5614185a0c203da0c1c18317ce0c4419493c3023e2ef426d87f317e9060e9a881d4830300140bfc4db14d505ee7c786211a8d05d6569890a82df144416c416d8bc24b6a0b1c7fb04aa058a015cabd005627c400292d514bd059e10d8f0282c7186c38b402ba26a00aa0b0c6bb10a20a3a0afc48b139e4ae2084c61b0c5a14a4781409f8212204a015c02b000a29c40ea815f178e0f2448884d1255100ae0af8bb7005607541e485951dfa027c487402b83aa001445284d10055057e1b9864717c207542ca834d0c162c9c2ed82e50912401c4f8415d9d4e4a420abc5c905e617920aac0cf01a21d920a8c1251215053e26d8be2828f4f0c4854143852a0a647aa413985ee0cd4451412f882e0752096c58b03a904860898c5281d724c42f840ab8ca602ac0a2403781d600dc6f3411d828a183c0f94119800a28aa085d13d2036130a07bc4db17e903ce452903b118903be8fd8a6081d325bc58e81c7175102ce12281eb1e5e03a405987ce81db00cc3a78e9281d703bc66940e991161c2206ecc510c6903660da815081ab033c87040cd89ae2bfa061c44f091102ee0db83fc81630b4c10e40af815e21b444481c7112902be49588cb124d02a67568d1b02c2393a052c05d01fd027e09591e681330aa41c44087857207dc918408586862242038c53f00e1020e7ae83c7079204e44b481251491018e117806281030ebc1274047820a011a03fc02d0259009e013811c80ef0a649684075a3ce0efc99c832c80e3187439e855c80df14bc10f4023880a0ffc2a092ac801f008c0078815155a126427340678016076c7ae85950f35008e00784590a4217340118e4708f607f2011c00f0c1614347819307253613ea007c067062e003c286806702d100864dd81ad13a1003e010800f0bde143427391e30e564802007c0210bde44f4011850d001e17fc2fa91b709fe090c233839d233610c403887b700de48fc24640718a1a17fc27f84670486391c31c85f311720352037c0050046143432287b707060b4416d807b0022099a030cc391946102c64e400f8a1a22cc007846d062e0332010c50d00c20414723850d00de008423984fa80df1624459402380ce14340118e470fc601862c48642804714343ff80670046120c0fe40238046019c03082cf073d008e2868e470bc2041c08481750045019e286846709f5018e79f8f3908163492030c50d155a13ec3ff849f20121eba02dd2071149015e97c931080ab0574853839e809710440ea4049802e387c4a64043808608e48bf4043808616ac94e8935050a08240458ab50bd1010e02585ab0c6a) (ReplayFast.packedGroup 6 0x1ec050852902da1232050c5b30c96053203dc0b101ca144c054820d00f500d630d8109055a00d405092db08da052c084861b055a00d405083c309be3eac321800f027a0e0409040a18a2605ba01ac1011e96137c0688109055a04e4050803509060f92050c61b026a043c1ae82672006414a01ac1091e96137c09c8003098e0754007801d000a14a42978483014205141018035029240b40318801029e09c409789550955053e43e8877102e21d20a4c0d102d104f60728625139904267a584df223200c408c8003801e186c08480028273003c30d81d30007000c13341358c36001408b412f97762c7c2ca8762823314a407d820d0919033608c80cd166204bc07889c6825f04d409740cd800a28ac09a8b2b03aa165406683cd138d03360ea813d165204d45958595000a28ac09c8b1b0bb60c8c170820f1076253c06688cc827b23343c080051456186c0078f4b19ae007426381a4827304d459581d50b2a0f1c77c8b2e826b1e0430d8f4b119a131c09c8b1f19ae2ca40ee8781108204d209cca8b119a00149e18a2a826b001451589c703aa135c09a8add0626147c597850124b60d9c90b41358a360092097cb2b25aa2a2a04ec00f0039000e001809c8243000c0b040a58006029202bc00300ad046e001929a822f000c3d141138006089a036c00300d903fe00180fe821f000c1f7410d8006046a07ec003022d03e6001821281e3000c79b40dd80061bca06dc0030409033e00190fc8157000c30440a9800618d2047c0030d8101860cd8a6a80bf29ac092898480bb06c40c8405b88d202ea02ac00324f603fa00ec01d20c2053a028c355091100765938005003a297a015c58f03a9007600e802b029e20c44f8401d829e23fc7a584c7003a137c9df8bb6803b053c47f8f4b098e186c00e8775159500765ef8291003a009447f814f1e96131c30d90810eea2be2015c14f00562f7201ec3c703a900c60019006805f05446e1401d800a297c55e897d1b8e23fa001c055005e1834305860f006200f4001805122664bd412c84db00b62fd2001c03100aa00bc30685f70bea182c00e805d00050076018802f03aa007402a85f70bea32742038ca319ee017612c857c8063075400e8031191a1034649403183aa00740188c8b0826324a00ec055003a18cc2f2860b0c1e139c02a802f0c1a17dc2fa860b194e000c2be8259192100f601e805580c2136c02e802f003a182c307861104be446401c875f00aa09640ef805e80c3136c02e802f0c16183c30880fd04be42e403e911900a2017c328875e80bf18cc00e82b50c1a182c16e8c4b189e314c000854b0532281202ec60b0c1e01742728f9719210176017805d2036322a02ec60b00ba18346498003005e04040ea801d081232342bc89a480bb1834305860f0902075464983e5191604d43ac403d803a3f7a017c02f0c1a182c307805d03aa43b401e92c307ca12048e88ca1082203e201ed0ed03aa01748ae81b900790176305860f039e182c30780da8063183c30683e50c6600c202ac60f0c220512018c38f02e100be306860b005e007413681d521da183c3089143006212241f2822b08d2123403084db053605140904031805e0074018860b0c1a099c001826d228607542c190ed0c1e18cc308808f08da15e402f841f08a2017415a80db00aa0a6c53b87e51301023e018860d0c16000c0ea90ed005e00742fb85f50c6615ec09a8f91011e134415a8c37071e00f2047c1d521da00c4017801d0c1a182c7c883d709a231bc61b8c87053200f42288c4280c303ec93e405d98aa1044611403b89b627e2018c02f21da30e46388ca70062075400e860d0c16183c3198415081e325c64283e508a20ad46208299021d00c623481d522aa06e2017c031005e01747ca803b005e00c412985f50bee01747ca85810c16136c5fa805b08da173c16f8643019e328c61c81d50922103c2948ca680b71354335403b834e17dc2fa93b280630754030802f03aa00c461c81b9007a11a410785f70bea094c01d857d080500ee63c801d1912182c307861105823174275852f18d2059402d86ec806300ec234802f03aa105c2098031186e0b040ea802f0c1a182c30786110b0613ac29780a90272051405580a1091900ee01781d50c1a182c3078c31193a06e40188c9b058231642c184eb02ca14bc63240318c1a17dc2fa860b0006094c2be402f805e30bc645805d0062324c7ca8c8d0076158c2b39297192900ee645805d1f2a323400e8c8301e2183430786330c2200ec33483ad191e08d44bb80dc8077007464180f1191611140eb8ee7191d00c600e826a805f30bc0978c92803b182c307801d035a075401d8031005e11dc8aa81d1186100c6018803b005e18342fb85f50c1616042f0800280630074018403b803a06ea017c01d005e00c612b8255185d00be0178cf7005e00c40ea860d0c1600ec00184d505fe2fd42cb8a02807706dc01d801d026a30e201dc02f003a182c5fa8cf7035100be2fb85f50afa4bd4319801d0c1a182c307825704a230ec61c8c29026a00bc0b883e5022630c2017c135003a40c461a860d0c160e3c7ce8c31185a152c2cf8c16803b17dc2fa81b319ee007409e81d5021a10540de401d83aa043420b81b30c6640c40da8171071e405c017808f22720a84153803b0c1e007430881490746))) (q (q (ReplayFast.packedGroup 6 0x499c0e681cb03820d147fc806b0d061ae202cc00501e20162034c0f1000a048405a8069247e1d9a034d2d50161019604c80b080b3046409080a12102049a02bc065040e01648a881bb02ce01a41bc85c3198604cc30f8f03001a044423591130aae001408b90a509d2256402b812880cb40b402cc5c30376330c3ab81630b86187c78185030b8606ec0998f03001a273c07d80e7040e07440238b4100b211ac30f8167000a17441298493070600940ed9131199e077c978811300ca031c0578d131a2e347c68a922f1a4d019630f81330b8606ec978811322623c0c00689cf01f6039c02381d5000a174403280af00c60d1c039841104e23d2478e8f430b3e2262039cf1f1e1e3c6c7a0922f1e7501960ea85630ba2002c20b841100ca077447d824d00e6229432e82170d8606b20efc0bb09c507767aa8ded052a3d82032d1310ce6032c8b080651f6d076e122805883af02846e180ac80b306ec09982071e06003400287fb008e0744136826b040207ec02c90df02e907465a0911283773c0c10385d702c704cc00680c919b104ce2d5870502660c1c170820706ce058c1c481a4826716ac2e185e4801f40ec0928556801b0034000848102a90036006819d0002003c00e8085084206ec099863f0a0213c2099c001001e00740428421247e2c8c3b3400d801e0074000923f0ece00342db845f010900360008133247e1d9c0ea800d0c3e39cc07b400d800248fc3b381d5078e10e40078339003a021421081d1001a1cec7e0400d800248fc3b381d5078e190421c800f06721bdc00e8085084207447e98fc11d2245547e284cf0b7e003407b41d180020912099d1970b5a074437b8641059e0c2c09941d1a47e0754000861f01ee39cc3b340e981d20e2c0a841cf89b63e8a030c4db00c1017e26d805e8343136c0d0417589b605d2074c4db01d103be26d80ee8043136c01041c789b628320d5c4db035506f626d81fe8377136c51641b989b61fe20dbc4db0e7d02fe26d80be836b136c4e441b389b61e1a0d8c4db0f3d06b626d859a8353136c41b41a789b620ca0d2c4db0fa1066e26d8bf882f7136c564417189b62faa0b7c4db167d05b626d8b4882cb136c558416189b627a20aec4db149d055626d8ba482a3136c58e414f89b62ed20a6c4db1751052e26d880a8293136c4b7413d89b6263a09cc4db133904be26d892e824f136c519412189b6288a08cc4db1435042626d8a9281ff136c50440f589b62802079c4db13a1035e26d876a819f136c60740c589b62b5205ac4db137d02c626d8a84815b136c4dd40a189b626aa04fc4db1309005626d8015254e2fba017c4db005d026626d83110f4a2fba042c4db17ed020e5ff801c8103126400e407da402007203dc249015501d627f801c80e335f400e40678b561e3c8fa90b30ea20b4423d40418c960bec8678721069a0c3c3c781d509b62fbc1be837b174a055407284591ce62fd201ac1c3024a0b1200dc37906c50066172809880071364133808101fd00060008f4b09be14a496d8005028a11b4297803f015100060008f4b0a5e000c0c884530151000e30d8f4b0a524b6c00080350c8601ec29784df0332046407a8d5f0005000601a861b1e9614a432192db00f611b429781d509be003c0028373214e000400d804104e21c4c033801900ea18bc0388dc3158d01d63178a6900e30b940664019898e0314172858f0b2a08447ae862f00322c7c23285a10b5e43e409340419e96186c29492db0b6e137c00288a50082019c3cd93370c5e1192020cf4b09be001401a88a50c3614a432192db00f616dc6e180f3065a057410788b500064cdc45f401b800a00d47a584df0e06006c107800f098e00744ff804080cf3d2c29492db0bba453a020c32d095a268200dc0351e96137c00287030002186c2948643214e4b6c236852f03aa131c020801b247e05a429f8071266a1c041df807513c2019a03ac4b3111d019e138828b124a01d449440419e96137c01a80010c3614a432190a725b601ec29781d500062244138859513ed006e0028083112d00061b98f4b006a186c294864325b601ec2368fab03aa137c007800520364464326810104b2097c03e80e500360e0414680a90bba02d40b4825b0ac6019c3818085000201044fb859501072eec4d393c3136d010672e8e63008239da03dc46d020e0b3c00440659eda0a6470a40359e9600d4032825f06e5019601a822d09be00d429780cf032a019401883e480cb14a401a837304a6003c26384df0a5e01ec06781d50522001404f8f5d00ca16542c5879b1e060842032c00509be051430d85290c86429c29781d502f609c447b8085010635fc76c8fe100ca385a04fc4df000a05140078035098e14a4297807b03aa027c66e8e8d08163a5204fc4df001e14a40ea801d013e3c0c050858b0305028630d877f1775027e294800f006a131c26f852f00f600c41b982530c36027c2c0853303aa083c05080ad17760f6425940ad853e154204fd2db08da05a203dd2db08da16dc06781d5003a00141cb915d2062405c2b98f03234a25dc97b8195091a039c03d8001013e02845f6829f1d0e38e42778e8a814300742ca92611775027e74d8e571d2e39047468283015901ee7ae80830f3623e42ca9071122a3f9a01ac03505fa3d2c01a807b01ae038404f407b89be) (ReplayFast.packedGroup 6 0x7c0454021800a00cc02e837903920674010819d0c7e02a4236803e806701741bc80850c9600cc033801d00b2020c021808d01da10c488f82ba80cf1d9c0aa893b028d00ce02e837906ce192c3b38085000a05fc001829106a201c401980cd0336069c0bd815502e20e24174920708420e2c83881f7038216ec359405d80ba0d843008640806700cc8e2405d8c961d9c042853706c609bc30b403d807a0552025c0ad012a0592013c027000a0174020c17b1b8605fa013c23f205a0d34002805d0082012c0a286b5254e009a020c093069a01a402080a900ce16d2034c23f205a0d34002805d028a012e74180691cf60ffc73e804b20363342034c06919ee39f2049c23f205a0d34002805d247e33d40a2848107363a0c1f280b91cf601a473e405d8126001402e80010535024e08f822280bb047c111805c812336441938d1080bb08fc027c00500be155a019c42102a9007e048801f0c3a335c019923f03e900ce00f80b101260244009915d0066038423692bd214a1b8c0274033803e02c404980910c3a335c0098033109e1b8c0f8845100ba02844c0819880bb01740274033803e02c404980b50122187466b80130b02036c816800300650036063804b001900ce42e80330f1a03f403781f108a2064205ac091003e1874009856522ba212a058c003003e02d425a80b108d6024430e8cd706de001c8cc8056816b007c89880908163457400f80910c3a335c0588951089e453a058c0b1003e024430e862f003e024430e8cd70006029a058d01b00e2045405880b500963cec2778eea816b33ec2778d1e8163348c0258f3c814f1f3c03182468143113c99285e88127007c048861d19ae0f7c036c00309110196959804b0125007e001801f07c6029a00fc005016a02440e989e10a7e0f6c0588013016e041c0828101019215942ab8065003e49f430f839506f201b408e934702ea094c050401f8162019408383dd00060aac00f40c9844220aa032c0b1048a019200fc0d1003d02de00180b507ba12340488459016102d63b380630167000c0cd40b1800607d4053c76700c6066a050c24d00d702840d581d680cb01ac0324091800602440fa80a7030604b45f640a78056060a04cc081097d024600080f7012200ac91f819a812303dc096876680d710a425d852f0aae406c569919d0852004c29784bb2036155c56980910ece018c035848103e2056a035d01b0aae2b4c03581f1260e0562048d23f07ba23aa035c45102f2064409c4065a036022c0328d6d009645747e34065a036022c032806b22ba35a2045d01b1ae2022c7eb807322ba3f2a045d01b1ae2029c21484bb0aae05ac741407f88d6466203cc08100e901ce20781d480d710340ea406988120752032c41903a9018e2ca81d4803b13e400e405989f6007202bc4fd0039015628b801c8093145400e4043893e0072014c00302d1009e02080b6804716ac01340218a5e086200dcea101ed006609e812f266e16e407b861f003204ba00bc0ef039e2982008c0350aad00360ee800d1c020a4c706400d8286079a001c0030041002603181d48007000c02b8ff70012040c18f8364801300340048003004a015c7fb860101d61ea4353861b0ece015c07b800d03aa162c05940098006015c004860100fe054a004c5ad02ae005c0018057030a17847fb87f5055d000e07880030702037c3984003801a000c07185c906fe191428c80431681000e00485e9002203c4001401186f20364948807905f1000e01180090bd200340128f1703aa184c00d822902be034400880031316254c9a88880802348fc002800d004a075402b8003002226444b686a11499004691f8005001a009402b8267027e0044202923f000a186c100905b205e0754006806312c202bc3e7858b04e2229496a886e800748fc30d905b0c5a003401280570c3600140ea826700060044100902f080a080a00dc02303aa015c07b80850036041c91f87670b164614941401b810a00242f4800d004a015c07b80050b8e039441689cf22b21be403c863f06ce006c0754023801a009400485e900ae001408085c701ca20b44e7915902be01e431f80f7010a0d9c1bc80eb0df2006e3d3801d084203a2004c0170c9a002200bc005247e141a004c08b0036004c064808d001a001401281ed002e002491f80230c3618b496d81bf0e663ebc72b8e6f1d3a3a5c2cf86dc80471d9c06b81b325aa06c200bc01700520014133923f047500860108023001a012490b903900a90126010804922b6003402ac35b02bd012683080208047008430d862d0042186c024800d0046414c0af862f22b5008e02b80210c36019424c806900b217243578e1f247e03940118055111a067a034c0db0205019600684e280b3003402c4049a47e16ac02484850042186c006806900ca171a034c5ab0042186c0c240658c5a01660c584e2804744d4010c085000a05fc078803b00421a9c032402181e20084048819d131a016401180658ece025c03240238b52067438881af1a7e21942ab830700ae003400281d523a213ac0118069254e122c554877301f604040ec8aab045621ac82686e680d306f40bb8ff327350166078803a804303c4034923f0ece016418980210f4a02b2010c06900b2001491f80f100ae03dc00685d10132008407980f50c320c4c0eb90c71d32)) (q (ReplayFast.packedGroup 6 0x12c002805b0016003423e85ab090a02849928f53004e008437d400b8012000c021806100ca001c002800d001e00441a8848901aa10e4018819702fa130c02d80a5002e445c80d801f006e213406e802d0512002c03a8e571e4a3c4c6f38f1d008a026c04340098006010c030800f0022002419080f90ca603c424440098006010c0258005000e092c25d8061001a004c0a0804d00a6005405d80090032122406a8791006201d4144800a8033004405480030086003c07885dd25e203e200ac00300860184070802f0035001e00180110086018400a40038002000c007810a800733dc0088015009e003400184bb00bd000e001801906de01fc0088015001a003c03284c3000e007c0158f471e8613bc7784019803a01e400c801b0236009400280cb08610096007872b0985007600780570006013c08d87b2803300340078011003a00940ca803900aa0124019400d80220064006803b00290036006800f00510066006800f003200a625e84bf07fe00d200cc03b0079003e00885ff00c2003c00a803c801f17fc03080810032003c0208029005f01fc01740418bfe000c030836e8053180c2ff8019008e16040308081233200a200cc5ff0c0e33dc02e810e801f17fc0258003096e0204030805900220024032836f002a01fc007806310b60142008c00100320042010c4bb003e09c2008c0110006000406180a8802301b4001800100820dbc0088021010201f4035810d0aea03f2010c00100060084036800500e221340068009008201bc051857f0246099c107807b001e019c941806880e3017403b40218006000401082d680df1814911934680db000c000802101aa173c0364065847a4d4a02fc02b0011004e8178012808f0964009403f84aa004a01ac03507ba42e402f8047022a00fa02fc05f00e100d603290b90972111400f805f006a015a032d0b909724c4c02b8047007f007c01ac193012201cc01f400d800601bc01a400b801a002a02ec5cb08ea0142017c46d00a100ae015802f00ba078a013c065004d00fe7f48fef09de3c2a00bc107007d004600b8010801f005c05340018002003a03bc135001d01be00b806e80eb005c0574007800e003a036c01705c6003a014c029001d01ae00b8231001d01a600b86dc80cf005c3e74063802e091a030ccd7001d017e00b872c80bb005c94f4059a696003a028d2db001d013e7a5800e809718b400740438c3a003a020c61b001d00fe00b830c807b005c0f5403b89be003a01ad131001d00be00b82328037038406880e308d6006a015c0170199009e06081308043003c30d87e0803720b403c40198bda4d4a00bd061001d0056047805080270dcc007401185d6019c89f9198801f004400a8841000a004c066800f0032010c00d801700d5006e91f8014802f006400d8043002e04e200dcffb00220054015801a8033003c0c0894306260054008832905ce431a00bc55703861f4c01a8a68802b00542ab8005001e010c0bd817f00be370a009c0110026003c0188ea126c60056001800f006200143b380150372018c0bf809701fd00563b38005001e00c400a8059007500563b392830109004e001802701ee0014008800f006213a42f58060802306040088027000a004c14d8557001e00c404f80cd05aa00ea009c557028e003c01880150e96250a008c557028e04ac8e891b2801f003c28d806c801f000c0cd8013002e021400881710c961d9c00780cd013a108400290710b6e16e400c80f706ce3c0428084f502fe05cc159809e801f0544008800502ba003c0b2813724cd003e002815d0022003c0a44017810a00440028013004229840a6816f01ea005c17282750ece0a740d0813c804300ec010809d010a004413a90d114260d9c00c900b0b4a052c0a8842306d647643e9821510bd0086002812700220d440e38ff9023100662db85b90081005e530809701e9004e01381708023250c00981a3002e004404e89430026068c002802100d2000c0c0801901fe04e4025816d017e01da00cc0851286004c0d18018802f00bc008809d000a00844a180690006033c07a80ef002e05bc02787d28033008401d80cd1286004404e806900424ccc00c402f802202744a180690042000c0a78161029a00bc0a440138042250c9b18244802300140bf8011013e0214009807501ed004e00985011286021402e861f0a7e05548078495036a06a4055813b0e9e0f6c9a04013928600f4059808301ee187c4018f010b6e004c01f4083810a01d605985b903120552009c013275a0692025c00302da06dc1c8402fa6660542008c1810096008401780ad00220422025c005004e155c0258a611b8e0312025c557004200140bf81c5024a370c025818c80834f6407b4021928600840028040809f047c04080990986131c1df8443087a061c20d813d274601d2010c021009d005e002801680d300840124067831e466201fc021015200941e184590a5e00fa02ec17b0ece00f496a818080b3085c0bf40438042005201ec021007500e605e867e804300c40018021091100ce04488b680430174010838106fe00140bf80330a220784192930f036100ce02e837f07020084288926d11e60392010c0210c9600cc02e838106f21d9c8528043007a14bc01c403d897a17fc3038ac5078500e61228557007200f437f4043848a) (q (ReplayFast.packedGroup 2 0x1e22002c00d01a6002400380030086001400780110016004c0cb817d098603743a780ab00463ca2009c003001a010c0308aa8801b002c001804300c200140048065000e012c006800f0986016c07883bf2036007c7f980131c420564013802110fa2294958886c8027001c007800909863fcc00180432036) (ReplayFast.packedGroup 0 0x3009e00042714003800a000c004804300c2003c261803f0246)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29542 : (runProg 6 (evenMask 217) (s29542,get4 s29542 0) p29542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5296,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5826,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z6975,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5415,Z1051,Z1051⟩,⟨(R u104 Z2070 104),(R Z6486 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3424,(R Z7133 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1223,Z5572,Z1223,Z1223⟩,⟨Z2401,(R Z6767 u77 77),Z2401,Z2401⟩,⟨(R (R Z3992 u76 76) u91 91),(R Z7334 u77 77),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨Z653,(R (R Z5023 u43 43) u107 107),Z653,Z653⟩,⟨(R u127 Z1595 127),(R Z5687 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2663 u116 116),Z6863,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4296,(R Z7590 u28 28),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4594 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5336 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨Z3071,Z7042,Z3071,Z3071⟩⟩,⟨⟨Z287,(R Z4788 u76 76),Z287,Z287⟩,⟨Z1105,(R (R Z5449 u91 91) u100 100),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3498,(R Z7176 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z443,(R (R Z4899 u76 76) u117 117),Z443,Z443⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6789,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4042 u76 76),Z7438,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u7 Z713 7),Z5198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5714,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6891 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4372,Z7637,Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4640,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5358 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6074,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7066 u77 77) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4811 u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6727,Z2186,Z2186⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩,⟨⟨(R Z487 u76 76),(R Z4956 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z5640,Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4108 u117 117),Z7473,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z768,(R Z5235 u100 100),Z768,Z768⟩,⟨Z1713,(R (R Z5758 u43 43) u107 107),Z1713,Z1713⟩,⟨(R Z2850 u63 63),(R Z6918 u77 77),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R Z4436 u43 43) u107 107),(R Z7742 u28 28),(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5383 u43 43) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1995 7),(R Z6266 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4843 u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5521 u100 100),Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),Z6749,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3756,(R Z7293 u77 77),Z3756,Z3756⟩⟩,⟨⟨Z548,(R Z4995 u100 100),Z548,Z548⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R Z5667 u100 100),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R Z2612 u116 116),Z6836,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4232,Z7515,Z4232,Z4232⟩⟩,⟨⟨Z799,(R (R Z5254 u100 100) u117 117),Z799,Z799⟩,⟨Z1757,(R (R Z5793 u43 43) u107 107),Z1757,Z1757⟩,⟨(R u104 Z2914 104),Z6939,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4488 u100 100),(R Z7801 u116 116),(R Z4488 u100 100),(R Z4488 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4544,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R (R u121 Z2964 121) u125 125),Z6981,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4771 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5432 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z6526 u116 116),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3430,Z7148,Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R (R Z4873 u43 43) u76 76) u107 107),Z387,Z387⟩,⟨(R u84 Z1227 84),(R Z5587 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6772 u77 77),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨(R Z4008 u76 76),(R (R Z7375 u77 77) u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5036,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5693 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,Z6868,Z2668,Z2668⟩,⟨(R Z4316 u91 91),(R (R Z7595 u28 28) u116 116),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4603 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5342,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1895,Z5974,Z1895,Z1895⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7049,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z292,(R Z4792 u76 76),Z292,Z292⟩,⟨Z1118,(R Z5454 u91 91),Z1118,Z1118⟩,⟨Z2151,(R Z6710 u116 116),Z2151,Z2151⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩,⟨⟨Z454,Z4927,Z454,Z454⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5618 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2485 104),Z6794,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z4064 u91 91),(R Z7445 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5204 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),Z6895,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4384,(R Z7646 u28 28),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5363,Z943,Z943⟩,⟨(R u104 Z1954 104),Z6110,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3318,Z7071,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4826 u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z6731,Z2253,Z2253⟩,⟨Z3642,(R Z7246 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z491,Z4977,Z491,Z491⟩,⟨Z1433,Z5650,Z1433,Z1433⟩,⟨Z2560,Z6817,Z2560,Z2560⟩,⟨(R Z4196 u91 91),(R Z7488 u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨Z775,Z5239,Z775,Z775⟩,⟨Z1726,Z5766,Z1726,Z1726⟩,⟨(R u127 Z2860 127),(R (R Z6922 u28 28) u77 77),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4452,(R Z7751 u28 28),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5387 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6342 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4847 u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z5525 u100 100),Z1202,Z1202⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6753,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3800,(R Z7299 u77 77),Z3800,Z3800⟩⟩,⟨⟨Z555,Z5002,Z555,Z555⟩,⟨Z1554,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1554,Z1554⟩,⟨Z2620,(R Z6841 u28 28),Z2620,Z2620⟩,⟨Z4244,(R Z7523 u28 28),Z4244,Z4244⟩⟩,⟨⟨(R Z806 u76 76),Z5266,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1761 u100 100),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2940 57),Z6947,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4492 u100 100),(R Z7821 u116 116),(R Z4492 u100 100),(R Z4492 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z869,(R (R (R Z5318 u43 43) u91 91) u107 107),Z869,Z869⟩,⟨Z1828,Z5854,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z261,(R (R (R Z4775 u43 43) u76 76) u107 107),Z261,Z261⟩,⟨Z1076,(R Z5440 u91 91),Z1076,Z1076⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6554 u28 28),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3446,Z7154,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z401 1),(R Z4880 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),(R Z5591 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u127 Z2435 127),(R (R Z6777 u77 77) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨(R Z4020 u76 76),Z7407,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5042,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5698 u100 100) u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2674,(R Z6881 u116 116),Z2674,Z2674⟩,⟨(R Z4332 u91 91),Z7612,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4612 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5349,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),Z5998,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3120 u128 128),(R Z7056 u77 77),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z296,(R Z4796 u76 76),Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z5462 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6716,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3522,Z7196,Z3522,Z3522⟩⟩,⟨⟨Z465,(R Z4940 u100 100),Z465,Z465⟩,⟨Z1317,(R (R Z5622 u43 43) u107 107),Z1317,Z1317⟩,⟨(R (R Z2503 u110 110) u128 128),Z6802,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4080,Z7461,Z4080,Z4080⟩⟩,⟨⟨(R u71 Z736 71),(R Z5212 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4399,Z7663,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4664,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R (R Z5373 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1963 104),(R Z6130 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3326,Z7075,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4834 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5488 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,(R Z6738 u28 28),Z2257,Z2257⟩,⟨Z3649,(R Z7263 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z515 u43 43),Z4985,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R Z5658 u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6822,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4206 u100 100),(R Z7502 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨Z780,Z5245,Z780,Z780⟩,⟨Z1734,Z5774,Z1734,Z1734⟩,⟨Z2878,(R Z6926 u77 77),Z2878,Z2878⟩,⟨Z4464,(R (R Z7757 u28 28) u116 116),Z4464,Z4464⟩⟩⟩,⟨⟨⟨Z141,(R Z4738 u76 76),Z141,Z141⟩,⟨Z1024,Z5394,Z1024,Z1024⟩,⟨(R u71 Z2018 71),(R Z6394 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3386,(R Z7118 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4857 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z5529 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6757,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3854,(R (R Z7305 u77 77) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z564,(R (R Z5012 u43 43) u107 107),Z564,Z564⟩,⟨Z1564,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),Z1564,Z1564⟩,⟨Z2633,(R (R Z6846 u28 28) u116 116),Z2633,Z2633⟩,⟨Z4264,Z7549,Z4264,Z4264⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5277 u43 43) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4508 u100 100),(R Z7838 u116 116),(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4576 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5324 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,Z5860,Z1838,Z1838⟩,⟨(R u57 Z3033 57),(R Z7020 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z269,(R (R Z4780 u76 76) u117 117),Z269,Z269⟩,⟨Z1088,(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3471,(R Z7168 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R Z4887 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5596 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2449 u107 107),(R Z6783 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4030 u76 76),Z7423,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5049,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1649,(R (R Z5703 u100 100) u117 117),Z1649,Z1649⟩,⟨Z2683,Z6887,Z2683,Z2683⟩,⟨(R Z4344 u91 91),(R Z7633 u28 28),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4624,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R (R (R Z5354 u43 43) u100 100) u107 107),Z910,Z910⟩,⟨Z1924,(R Z6022 u116 116),Z1924,Z1924⟩,⟨(R u127 Z3255 127),(R Z7060 u77 77),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4802 u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6720,Z2171,Z2171⟩,⟨Z3547,Z7203,Z3547,Z3547⟩⟩,⟨⟨Z483,(R Z4948 u117 117),Z483,Z483⟩,⟨(R Z1337 u94 94),Z5632,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2515 57),Z6806,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4096,(R Z7466 u116 116),Z4096,Z4096⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5218 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5754 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z6905,Z2826,Z2826⟩,⟨Z4416,Z7708,Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4679 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z5378 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5506 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,Z6744,Z2261,Z2261⟩,⟨Z3670,(R Z7270 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4991 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5663 u43 43) u100 100) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),Z6830,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R Z4220 u43 43) u107 107),Z7508,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨Z787,(R Z5250 u100 100),Z787,Z787⟩,⟨Z1744,(R Z5784 u117 117),Z1744,Z1744⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6934,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R Z4476 u100 100),(R Z7765 u28 28),(R Z4476 u100 100),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1041,(R Z5404 u117 117),Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z6442 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3413,(R Z7128 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4864 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,(R (R Z5552 u43 43) u107 107),Z1217,Z1217⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z6762 u116 116),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨(R Z3974 u76 76),(R Z7320 u77 77),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z620,Z5018,Z620,Z620⟩,⟨(R u127 Z1583 127),(R Z5681 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2658,Z6856,Z2658,Z2658⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7578 u28 28),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5283 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R (R Z5814 u43 43) u107 107),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2952 121),Z6971,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4539 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5835,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z5419 u91 91) u100 100),Z1054,Z1054⟩,⟨(R u104 Z2071 104),(R Z6494 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3425,(R (R Z7135 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,Z5574,Z1224,Z1224⟩,⟨Z2403,(R Z6768 u77 77),Z2403,Z2403⟩,⟨(R Z3996 u76 76),(R (R Z7343 u28 28) u77 77),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z654,(R (R (R Z5025 u43 43) u107 107) u117 117),Z654,Z654⟩,⟨(R Z1600 u91 91),(R (R Z5689 u100 100) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2664 u116 116),Z6865,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4300 u117 117),(R Z7591 u28 28),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4598 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z5338,Z895,Z895⟩,⟨Z1885,Z5958,Z1885,Z1885⟩,⟨Z3079,(R Z7043 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z288,(R Z4789 u76 76),Z288,Z288⟩,⟨Z1106,(R (R (R Z5450 u91 91) u100 100) u117 117),Z1106,Z1106⟩,⟨(R Z2131 u107 107),(R Z6646 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3500,(R (R Z7178 u28 28) u77 77),Z3500,Z3500⟩⟩,⟨⟨Z446,(R Z4901 u76 76),Z446,Z446⟩,⟨(R Z1282 u91 91),(R Z5613 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6790,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4044 u76 76),Z7440,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5199 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6892,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4376 u100 100),Z7639,(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z5359 u100 100) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6086,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7068,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4814 u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u110 110),Z6728,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3633,(R Z7228 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z488 u76 76),(R Z4960 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5641,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4112,(R Z7477 u116 116),Z4112,Z4112⟩⟩,⟨⟨Z770,Z5236,Z770,Z770⟩,⟨Z1718,(R (R Z5759 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u127 Z2856 127),(R Z6919 u77 77),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z4440,(R Z7744 u28 28),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1996 7),(R (R Z6286 u77 77) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,(R Z7105 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4844 u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5522 u100 100),Z1184,Z1184⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6750,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3757,(R Z7295 u77 77),Z3757,Z3757⟩⟩,⟨⟨Z550,(R Z4996 u100 100),Z550,Z550⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R Z5668 u100 100) u117 117),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨Z2613,(R Z6837 u116 116),Z2613,Z2613⟩,⟨Z4236,Z7516,Z4236,Z4236⟩⟩,⟨⟨Z800,(R Z5255 u100 100),Z800,Z800⟩,⟨Z1758,(R (R Z5794 u43 43) u107 107),Z1758,Z1758⟩,⟨(R u104 Z2920 104),Z6940,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4489 u100 100),Z7804,(R Z4489 u100 100),(R Z4489 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5315 u91 91) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5847 u117 117),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6983,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4772 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z5434 u43 43) u91 91) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6538 u28 28),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3441,Z7149,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R Z5588 u100 100),Z1228,Z1228⟩,⟨Z2429,(R Z6773 u77 77),Z2429,Z2429⟩,⟨(R Z4012 u76 76),(R (R Z7381 u77 77) u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5038 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5694 u100 100) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z6871,Z2669,Z2669⟩,⟨(R Z4320 u91 91),(R Z7596 u28 28),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4604 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R (R Z5343 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7051 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z293,(R Z4793 u76 76),Z293,Z293⟩,⟨Z1121,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1121,Z1121⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6713,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3506,(R Z7192 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z456,Z4930,Z456,Z456⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5619 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2487,Z6795,Z2487,Z2487⟩,⟨Z4068,(R Z7446 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u7 Z722 7),Z5206,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2812 126),Z6897,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z7648 u28 28),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4658 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5365,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),(R Z4828 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5481 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z6732 u77 77),Z2254,Z2254⟩,⟨Z3644,(R Z7249 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z492 u76 76),(R Z4979 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1435 84),(R Z5653 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2576,Z6818,Z2576,Z2576⟩,⟨Z4200,Z7489,Z4200,Z4200⟩⟩,⟨⟨Z777,Z5240,Z777,Z777⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,⟨(R u127 Z2868 127),(R Z6923 u77 77),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4456 u117 117),(R (R Z7752 u28 28) u116 116),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5388 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6370,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3382,Z7111,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),(R Z4849 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z5526 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6754 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3823,(R Z7300 u77 77),Z3823,Z3823⟩⟩,⟨⟨Z557,Z5006,Z557,Z557⟩,⟨Z1555,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1555,Z1555⟩,⟨Z2623,(R Z6842 u28 28),Z2623,Z2623⟩,⟨Z4248,(R (R Z7529 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5268 u43 43) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1762 u100 100),(R (R Z5800 u43 43) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2941 57),(R Z6949 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4494 u100 100),Z7822,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R Z5319 u91 91),Z873,Z873⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨Z3018,(R (R Z6999 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z265,(R Z4776 u76 76),Z265,Z265⟩,⟨Z1077,(R Z5441 u91 91),Z1077,Z1077⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R Z6562 u28 28) u116 116),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3449,Z7155,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z402 1),(R Z4883 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R Z5592 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 Z2437 127),Z6779,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨(R Z4024 u76 76),(R Z7409 u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5043 u117 117),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1637,(R Z5699 u100 100),Z1637,Z1637⟩,⟨Z2677,Z6884,Z2677,Z2677⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7616 u116 116),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4613 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5350,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),Z6002,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3204 126),(R Z7057 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z297,(R Z4797 u76 76),Z297,Z297⟩,⟨(R Z1127 u94 94),(R (R (R Z5464 u43 43) u91 91) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6717,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3524,Z7198,Z3524,Z3524⟩⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨Z1322,(R (R Z5623 u43 43) u107 107),Z1322,Z1322⟩,⟨Z2507,Z6803,Z2507,Z2507⟩,⟨Z4084,Z7462,Z4084,Z4084⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),(R Z6901 u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4400,(R Z7691 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z5375,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1966 104),Z6138,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3327,Z7076,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z324 71),(R Z4835 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z5490 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,Z6740,Z2258,Z2258⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩,⟨⟨(R Z518 u43 43),(R Z4987 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R (R Z5659 u100 100) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6823,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4208 u100 100),Z7503,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩,⟨⟨Z782,(R Z5247 u100 100),Z782,Z782⟩,⟨Z1735,Z5776,Z1735,Z1735⟩,⟨Z2885,(R Z6928 u77 77),Z2885,Z2885⟩,⟨(R Z4470 u100 100),(R Z7758 u28 28),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4739 u76 76) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1025,Z5397,Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z6410 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,Z7119,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,(R Z5530 u100 100),Z1212,Z1212⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6758,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3866,(R Z7308 u77 77),Z3866,Z3866⟩⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨Z1565,(R (R (R Z5677 u43 43) u100 100) u107 107),Z1565,Z1565⟩,⟨Z2651,(R Z6847 u28 28),Z2651,Z2651⟩,⟨(R Z4268 u100 100),Z7567,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩,⟨⟨Z811,(R (R Z5278 u43 43) u107 107),Z811,Z811⟩,⟨(R Z1787 u43 43),(R (R Z5808 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6957 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4514,(R Z7842 u116 116),Z4514,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4580,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5325 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7037 u77 77),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z270,(R Z4781 u76 76),Z270,Z270⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5446 u91 91) u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3472,(R Z7170 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z428 65),(R Z4891 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5599 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨(R (R Z4036 u76 76) u117 117),Z7427,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5705 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2688 u20 20),Z6888,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7634,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4628,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R Z5355 u100 100),Z915,Z915⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u127 Z3256 127),(R Z7061 u77 77),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5471 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6722,Z2177,Z2177⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨Z1338,(R Z5634 u117 117),Z1338,Z1338⟩,⟨(R u57 Z2518 57),Z6807,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4098,Z7468,Z4098,Z4098⟩⟩,⟨⟨(R u71 Z751 71),(R Z5220 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z5755 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,Z6906,Z2828,Z2828⟩,⟨Z4427,(R Z7728 u116 116),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4680 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z5379,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),Z6206,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5509 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,Z6745,Z2262,Z2262⟩,⟨Z3725,Z7274,Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4992 u100 100),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5664 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),Z6832,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4224,(R Z7510 u116 116),Z4224,Z4224⟩⟩,⟨⟨Z788,(R Z5251 u100 100),Z788,Z788⟩,⟨Z1746,Z5786,Z1746,Z1746⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6936 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R Z7768 u28 28) u116 116),(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4743 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1044,Z5405,Z1044,Z1044⟩,⟨(R u104 Z2058 104),Z6446,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3415,(R Z7129 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4865 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1219 84),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z6764 u77 77),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨(R Z3976 u76 76),(R (R Z7322 u28 28) u77 77),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R u127 Z1588 127),(R (R Z5683 u100 100) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2660 u116 116),Z6859,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4284,Z7587,Z4284,Z4284⟩⟩,⟨⟨(R u65 Z840 65),(R Z5288 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5823,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4540 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z5839 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),Z6978,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z5429 u91 91),Z1060,Z1060⟩,⟨(R u104 Z2072 104),Z6506,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1225 84),Z5575,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2423 u43 43),(R (R Z6769 u28 28) u77 77),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R Z4000 u76 76),(R (R (R Z7360 u28 28) u77 77) u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z657,(R (R Z5027 u43 43) u107 107),Z657,Z657⟩,⟨Z1606,(R Z5690 u100 100),Z1606,Z1606⟩,⟨Z2665,Z6866,Z2665,Z2665⟩,⟨Z4304,(R Z7593 u28 28),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4600 u43 43) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5340 u100 100),Z897,Z897⟩,⟨Z1888,Z5962,Z1888,Z1888⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7044,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z289,(R (R (R Z4790 u43 43) u76 76) u107 107),Z289,Z289⟩,⟨Z1112,(R (R Z5451 u91 91) u100 100),Z1112,Z1112⟩,⟨Z2136,Z6650,Z2136,Z2136⟩,⟨Z3501,(R Z7184 u77 77),Z3501,Z3501⟩⟩,⟨⟨Z452,Z4921,Z452,Z452⟩,⟨Z1288,Z5615,Z1288,Z1288⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z6791 u116 116),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z4056,(R Z7442 u116 116),Z4056,Z4056⟩⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5723 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6893,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4379,(R Z7641 u116 116),Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5360 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1951 104),(R Z6094 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7069,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u110 110),(R Z6729 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3635,Z7232,Z3635,Z3635⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4962 u91 91) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5645,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2547 121),Z6815,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4116,(R Z7484 u116 116),Z4116,Z4116⟩⟩,⟨⟨Z771,Z5237,Z771,Z771⟩,⟨Z1723,(R Z5764 u117 117),Z1723,Z1723⟩,⟨Z2858,(R Z6920 u77 77),Z2858,Z2858⟩,⟨Z4447,(R Z7748 u28 28),Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4702,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5385 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6318,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1197,Z1197⟩,⟨(R (R Z2291 u76 76) u107 107),Z6751,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3795,(R (R Z7297 u28 28) u77 77),Z3795,Z3795⟩⟩,⟨⟨Z551,(R (R Z4998 u100 100) u117 117),Z551,Z551⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5669 u100 100),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨Z2618,Z6838,Z2618,Z2618⟩,⟨(R Z4239 u117 117),Z7518,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z804,(R Z5256 u100 100),Z804,Z804⟩,⟨(R Z1759 u100 100),(R (R Z5796 u43 43) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6942,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4490 u100 100),(R Z7813 u116 116),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R Z5316 u91 91),Z859,Z859⟩,⟨Z1826,(R Z5848 u117 117),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6985,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4773 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5437 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6542 u28 28),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3443,(R Z7150 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R Z4877 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R (R (R Z5589 u43 43) u100 100) u107 107),Z1232,Z1232⟩,⟨(R u127 Z2430 127),(R Z6775 u77 77),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R Z7393 u77 77) u116 116),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5039,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5695 u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z6872 u116 116),Z2671,Z2671⟩,⟨(R (R Z4321 u91 91) u100 100),Z7608,(R (R Z4321 u91 91) u100 100),(R (R Z4321 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5346,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z5982,Z1902,Z1902⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7053 u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R Z4794 u76 76),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5456 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6714,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7194,Z3517,Z3517⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5620 u43 43) u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2489 104),Z6799,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4072,(R Z7449 u28 28),Z4072,Z4072⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5210 u91 91) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),Z6898,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4392,(R (R Z7650 u28 28) u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4660 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z5367,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1960,Z6122,Z1960,Z1960⟩,⟨Z3321,Z7073,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4829 u43 43) u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,Z6733,Z2255,Z2255⟩,⟨Z3645,(R Z7253 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R u84 Z1438 84),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6819 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4204,(R Z7491 u28 28),Z4204,Z4204⟩⟩,⟨⟨Z778,(R Z5243 u117 117),Z778,Z778⟩,⟨Z1730,(R Z5770 u117 117),Z1730,Z1730⟩,⟨(R u127 Z2869 127),(R Z6924 u77 77),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4460,(R Z7753 u28 28),Z4460,Z4460⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5391,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6374,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3384,Z7114,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z4851 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5527 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z6755,Z2295,Z2295⟩,⟨Z3824,(R Z7301 u77 77),Z3824,Z3824⟩⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨Z1558,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1558,Z1558⟩,⟨Z2629,(R Z6844 u28 28),Z2629,Z2629⟩,⟨(R Z4256 u91 91),Z7539,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨Z808,(R Z5273 u117 117),Z808,Z808⟩,⟨Z1763,(R (R Z5804 u43 43) u107 107),Z1763,Z1763⟩,⟨(R u57 Z2945 57),Z6952,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4496 u100 100),(R Z7828 u116 116),(R Z4496 u100 100),(R Z4496 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,(R Z5320 u91 91),Z881,Z881⟩,⟨Z1833,(R Z5857 u117 117),Z1833,Z1833⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,(R Z4777 u76 76),Z267,Z267⟩,⟨Z1079,(R (R Z5443 u91 91) u100 100),Z1079,Z1079⟩,⟨Z2083,(R Z6566 u28 28),Z2083,Z2083⟩,⟨Z3469,(R Z7156 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4885 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R (R Z5594 u100 100) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u127 Z2441 127),Z6781,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨(R Z4026 u76 76),(R Z7413 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5044,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1638,(R Z5700 u100 100),Z1638,Z1638⟩,⟨Z2678,(R Z6885 u77 77),Z2678,Z2678⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7621 u116 116),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4614 u43 43) u107 107),Z35,Z35⟩,⟨Z907,(R Z5352 u100 100),Z907,Z907⟩,⟨(R Z1922 u117 117),Z6006,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z7058 u28 28) u77 77),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4800 u76 76) u91 91),Z298,Z298⟩,⟨(R Z1128 u94 94),(R Z5465 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,Z6718,Z2164,Z2164⟩,⟨Z3545,Z7199,Z3545,Z3545⟩⟩,⟨⟨Z473,Z4946,Z473,Z473⟩,⟨Z1328,(R Z5628 u117 117),Z1328,Z1328⟩,⟨(R u57 Z2509 57),(R Z6804 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4088 u43 43) u107 107),Z7464,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5214 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5750,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2821 u117 117),Z6902,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4408 u117 117),(R (R Z7695 u28 28) u116 116),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),Z5376,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1969,Z6142,Z1969,Z1969⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R Z4836 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5492 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3661,Z7268,Z3661,Z3661⟩⟩,⟨⟨(R Z519 u43 43),Z4988,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1464,(R Z5660 u100 100),Z1464,Z1464⟩,⟨Z2596,Z6826,Z2596,Z2596⟩,⟨Z4211,Z7505,Z4211,Z4211⟩⟩,⟨⟨Z783,(R Z5248 u100 100),Z783,Z783⟩,⟨Z1736,Z5777,Z1736,Z1736⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z6930 u77 77) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R Z4472 u100 100),(R Z7763 u28 28),(R Z4472 u100 100),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨Z163,(R Z4740 u76 76),Z163,Z163⟩,⟨Z1032,(R Z5399 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6418,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3390,Z7124,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z4862 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5540,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6760,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R Z7309 u77 77),Z3868,Z3868⟩⟩,⟨⟨Z615,Z5016,Z615,Z615⟩,⟨(R Z1577 u63 63),(R (R (R Z5678 u43 43) u100 100) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2652,Z6849,Z2652,Z2652⟩,⟨Z4272,(R Z7568 u28 28),Z4272,Z4272⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5809 u43 43) u107 107),Z1788,Z1788⟩,⟨(R u121 Z2949 121),Z6959,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4518 u43 43) u107 107),(R Z7849 u116 116),(R (R Z4518 u43 43) u107 107),(R (R Z4518 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z5328 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨(R u121 Z3046 121),Z7038,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z271,(R Z4782 u76 76),Z271,Z271⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5447 u91 91) u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z6622 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z7172 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z436 u77 77),(R Z4892 u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1271 121),Z5606,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2461,Z6786,Z2461,Z2461⟩,⟨(R Z4038 u76 76),(R Z7432 u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u7 Z707 7),Z5054,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5709,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2689 u20 20),Z6889,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4360 u91 91),Z7635,(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5356 u100 100),Z932,Z932⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6030,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u127 Z3257 127),(R Z7062 u77 77),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u110 110),Z6724,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3609,Z7211,Z3609,Z3609⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R Z1339 u94 94),Z5635,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2524 57),(R Z6808 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4100,Z7471,Z4100,Z4100⟩⟩,⟨⟨Z758,(R Z5223 u100 100),Z758,Z758⟩,⟨Z1706,(R (R Z5756 u43 43) u107 107),Z1706,Z1706⟩,⟨Z2829,Z6913,Z2829,Z2829⟩,⟨Z4428,(R (R Z7739 u28 28) u116 116),Z4428,Z4428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),(R Z6226 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,(R Z7093 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4841 u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5512 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2266 u43 43),(R Z6746 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3750,Z7275,Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z4993 u43 43) u100 100) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1484,(R Z5665 u100 100),Z1484,Z1484⟩,⟨(R Z2610 u116 116),Z6833,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4228,Z7511,Z4228,Z4228⟩⟩,⟨⟨Z794,(R Z5252 u100 100),Z794,Z794⟩,⟨Z1755,(R (R Z5790 u43 43) u107 107),Z1755,Z1755⟩,⟨(R u104 Z2907 104),Z6937,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R (R Z4480 u43 43) u100 100) u107 107),Z7799,(R (R (R Z4480 u43 43) u100 100) u107 107),(R (R (R Z4480 u43 43) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4745 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R Z5412 u117 117),Z1046,Z1046⟩,⟨(R u104 Z2059 104),Z6462,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3420,(R Z7130 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z365 71),(R Z4866 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),(R (R Z5557 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z6765 u77 77),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨(R Z3984 u76 76),(R Z7332 u77 77),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z625,(R (R Z5021 u43 43) u107 107),Z625,Z625⟩,⟨(R u127 Z1589 127),(R Z5684 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2661 u116 116),Z6860,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4288,(R Z7588 u28 28),Z4288,Z4288⟩⟩,⟨⟨(R u65 Z843 65),Z5290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5824 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4543,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5308 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R Z6980 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4768 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5431 u91 91) u100 100),Z1070,Z1070⟩,⟨(R u104 Z2076 104),Z6518,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1226 84),Z5584,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2425 u63 63),(R Z6770 u77 77),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7373 u77 77),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨Z663,(R Z5032 u117 117),Z663,Z663⟩,⟨Z1614,(R Z5691 u100 100),Z1614,Z1614⟩,⟨Z2667,(R Z6867 u116 116),Z2667,Z2667⟩,⟨Z4308,(R Z7594 u28 28),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4602 u43 43) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5341,Z899,Z899⟩,⟨Z1893,Z5970,Z1893,Z1893⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7046,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z290,(R Z4791 u76 76),Z290,Z290⟩,⟨Z1114,(R (R Z5452 u91 91) u100 100),Z1114,Z1114⟩,⟨Z2145,(R Z6694 u116 116),Z2145,Z2145⟩,⟨Z3503,(R (R Z7186 u77 77) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z453,Z4924,Z453,Z453⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5617 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6792,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4060,Z7443,Z4060,Z4060⟩⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6894,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4380,Z7642,Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5361 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1953 104),(R Z6106 u77 77),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7070,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4824 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6730,Z2242,Z2242⟩,⟨Z3641,Z7244,Z3641,Z3641⟩⟩,⟨⟨(R Z490 u76 76),(R Z4964 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5648 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4192,(R Z7486 u116 116),Z4192,Z4192⟩⟩,⟨⟨Z774,(R (R Z5238 u43 43) u107 107),Z774,Z774⟩,⟨Z1724,Z5765,Z1724,Z1724⟩,⟨(R u127 Z2859 127),(R Z6921 u77 77),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z4448,(R Z7750 u28 28),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5386 u43 43) u107 107) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6322,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3376,(R Z7108 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z334,(R (R Z4846 u76 76) u100 100),Z334,Z334⟩,⟨Z1198,(R Z5524 u100 100),Z1198,Z1198⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6752,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3799,(R Z7298 u77 77),Z3799,Z3799⟩⟩,⟨⟨Z553,(R Z5000 u100 100),Z553,Z553⟩,⟨Z1553,(R Z5670 u100 100),Z1553,Z1553⟩,⟨Z2619,(R Z6840 u28 28),Z2619,Z2619⟩,⟨(R Z4240 u117 117),(R Z7520 u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5259 u43 43) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1760 u100 100),(R (R Z5797 u43 43) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2939 57),(R Z6944 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4491 u100 100),(R Z7815 u116 116),(R Z4491 u100 100),(R Z4491 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4554 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R Z5317 u91 91),Z864,Z864⟩,⟨Z1827,Z5850,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6988,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,(R Z4774 u76 76),Z247,Z247⟩,⟨(R Z1075 u117 117),(R (R Z5439 u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2080 104),(R Z6546 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3445,Z7152,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4879 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5590 u100 100),Z1235,Z1235⟩,⟨Z2431,(R Z6776 u77 77),Z2431,Z2431⟩,⟨(R (R (R Z4016 u43 43) u76 76) u107 107),Z7404,(R (R (R Z4016 u43 43) u76 76) u107 107),(R (R (R Z4016 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z689,Z5040,Z689,Z689⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5696 u100 100),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2672,(R Z6879 u116 116),Z2672,Z2672⟩,⟨(R Z4328 u91 91),(R Z7610 u116 116),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4610 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z5348 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R Z5990 u28 28),Z1919,Z1919⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7054 u77 77),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4795 u76 76) u117 117),Z295,Z295⟩,⟨(R Z1124 u94 94),(R Z5458 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6715 u77 77),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3519,Z7195,Z3519,Z3519⟩⟩,⟨⟨Z462,Z4935,Z462,Z462⟩,⟨Z1316,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1316,Z1316⟩,⟨(R u104 Z2498 104),Z6800,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z4076 u100 100),(R (R Z7451 u28 28) u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5211 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),(R Z6899 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4396,Z7654,Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4662,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u91 91),Z5371,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1962 104),Z6126,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3322,Z7074,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z321 71),(R Z4832 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5485 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,Z6737,Z2256,Z2256⟩,⟨Z3647,(R (R Z7255 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z514,(R (R Z4982 u43 43) u107 107),Z514,Z514⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5655 u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6820,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4205 u100 100),Z7501,(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩,⟨⟨Z779,Z5244,Z779,Z779⟩,⟨Z1732,Z5772,Z1732,Z1732⟩,⟨(R Z2874 u117 117),(R Z6925 u77 77),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4462,(R Z7755 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4736 u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5393 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6386,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3385,(R Z7116 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z4853 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R (R Z5528 u100 100) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,Z6756,Z2310,Z2310⟩,⟨Z3825,(R Z7303 u77 77),Z3825,Z3825⟩⟩,⟨⟨Z561,Z5010,Z561,Z561⟩,⟨Z1559,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1559,Z1559⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩,⟨Z4260,Z7542,Z4260,Z4260⟩⟩,⟨⟨(R Z809 u76 76),Z5275,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1764 u100 100),(R (R Z5805 u43 43) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4506 u100 100),(R Z7830 u116 116),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5323 u91 91) u117 117),Z882,Z882⟩,⟨Z1834,(R Z5858 u117 117),Z1834,Z1834⟩,⟨(R u57 Z3022 57),(R Z7014 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4778 u76 76),Z268,Z268⟩,⟨Z1082,(R (R Z5444 u91 91) u100 100),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,(R Z7161 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R Z4886 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5595 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2443 127),Z6782,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨(R Z4028 u76 76),Z7416,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5045,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1640,(R (R Z5702 u100 100) u117 117),Z1640,Z1640⟩,⟨Z2680,Z6886,Z2680,Z2680⟩,⟨(R Z4340 u91 91),Z7622,(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4616 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5353 u100 100),Z908,Z908⟩,⟨(R Z1923 u117 117),Z6014,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z3254 127),(R Z7059 u77 77),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4801 u76 76) u91 91) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5467 u91 91),Z1129,Z1129⟩,⟨Z2166,Z6719,Z2166,Z2166⟩,⟨Z3546,(R Z7200 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z476,Z4947,Z476,Z476⟩,⟨(R Z1336 u94 94),Z5630,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2512 57),Z6805,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4092,Z7465,Z4092,Z4092⟩⟩,⟨⟨(R u71 Z748 71),(R Z5216 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z5753 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,⟨Z4412,Z7705,Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z5377,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1975 u110 110),(R Z6162 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3352,(R Z7080 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4838 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5497 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,Z6742,Z2260,Z2260⟩,⟨Z3663,Z7269,Z3663,Z3663⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4989,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5661 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2605,(R Z6827 u116 116),Z2605,Z2605⟩,⟨Z4216,Z7506,Z4216,Z4216⟩⟩,⟨⟨Z784,(R (R (R Z5249 u43 43) u100 100) u107 107),Z784,Z784⟩,⟨Z1743,Z5781,Z1743,Z1743⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6932,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R Z4473 u100 100),(R (R Z7764 u28 28) u116 116),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4741 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1038,Z5401,Z1038,Z1038⟩,⟨(R u71 Z2022 71),Z6422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3412,(R Z7126 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z5549,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6761,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3966,(R (R Z7310 u28 28) u77 77),Z3966,Z3966⟩⟩,⟨⟨Z618,(R Z5017 u117 117),Z618,Z618⟩,⟨(R Z1579 u63 63),(R Z5680 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2657,Z6850,Z2657,Z2657⟩,⟨Z4276,Z7572,Z4276,Z4276⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5282 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4520 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4592 u43 43) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z892 84),Z5334,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1876,(R Z5869 u117 117),Z1876,Z1876⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7041,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z284,(R (R Z4787 u76 76) u100 100),Z284,Z284⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5448 u91 91) u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3491,(R Z7173 u77 77),Z3491,Z3491⟩⟩,⟨⟨Z440,(R Z4896 u76 76),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5608 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6787,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4040 u76 76),Z7437,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5196 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5712,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2735,Z6890,Z2735,Z2735⟩,⟨(R Z4364 u91 91),Z7636,(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z5357 u100 100),Z935,Z935⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6062 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7064 u77 77),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4810 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u110 110),Z6725,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3611,(R Z7217 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z486,(R (R Z4954 u91 91) u100 100),Z486,Z486⟩,⟨(R Z1340 u94 94),Z5636,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4104,(R Z7472 u116 116),Z4104,Z4104⟩⟩,⟨⟨Z764,Z5233,Z764,Z764⟩,⟨Z1712,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1712,Z1712⟩,⟨Z2848,(R Z6917 u77 77),Z2848,Z2848⟩,⟨Z4432,(R Z7741 u28 28),Z4432,Z4432⟩⟩⟩,⟨⟨⟨Z88,Z4686,Z88,Z88⟩,⟨(R u84 Z1010 84),(R (R Z5382 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R Z6262 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,Z7095,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4842 u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,(R Z6748 u77 77),Z2280,Z2280⟩,⟨Z3752,(R Z7276 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z547,(R Z4994 u100 100),Z547,Z547⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5666 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2611,Z6835,Z2611,Z2611⟩,⟨Z4231,(R Z7512 u28 28),Z4231,Z4231⟩⟩,⟨⟨Z798,(R Z5253 u100 100),Z798,Z798⟩,⟨Z1756,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1756,Z1756⟩,⟨Z2908,Z6938,Z2908,Z2908⟩,⟨(R Z4484 u100 100),Z7800,(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨Z194,(R Z4746 u76 76),Z194,Z194⟩,⟨Z1049,(R Z5413 u117 117),Z1049,Z1049⟩,⟨(R u104 Z2064 104),Z6466,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),(R Z5562 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z6766 u77 77),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨(R Z3988 u76 76),(R (R Z7333 u28 28) u77 77),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z652,(R (R Z5022 u43 43) u107 107),Z652,Z652⟩,⟨(R u127 Z1594 127),(R Z5685 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2662 u116 116),(R Z6861 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4292,(R Z7589 u28 28),Z4292,Z4292⟩⟩,⟨⟨(R u65 Z845 65),(R Z5294 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),Z5825,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2956 121),Z6974,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29542 ok29542)
