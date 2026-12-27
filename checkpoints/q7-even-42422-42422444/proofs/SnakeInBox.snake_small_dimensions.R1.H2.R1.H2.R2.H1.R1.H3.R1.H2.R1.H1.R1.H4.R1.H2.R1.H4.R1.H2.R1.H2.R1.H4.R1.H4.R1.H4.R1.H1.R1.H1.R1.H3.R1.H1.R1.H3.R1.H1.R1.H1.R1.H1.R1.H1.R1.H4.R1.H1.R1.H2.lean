import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949679992668188) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 116556688949320) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712335) (lf 101165404733462) (lf 1712335) (lf 1712335)) (lf 3244337)) (node (node (lf 95118293049477) (lf 9150566939844758159404) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1117015861346893920) (lf 3154468903) (lf 3154468903)) (node (lf 1843297) (lf 7231979450987862016036) (lf 1843297) (lf 1843297)) (lf 102258474139659)) (node (node (lf 83417800140907063963435012) (lf 918836583665713206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 279253416822489110) (lf 134701181026340) (lf 279253416822489110) (lf 279253416822489110)) (lf 130857051963562) (lf 9150287705672744402968)) (node (node (lf 15944663597068) (lf 1026922976333332538) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 7010429357724455305228) (lf 46734412161093) (lf 46734412161093)) (lf 69826438225983) (lf 7822338305145354944536))) (node (node (node (lf 1089541) (lf 9150593952646429409308) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 136347898544200) (lf 12416589991) (lf 12416589991)) (node (lf 132505178595533) (lf 1071953475719790614) (lf 132505178595533) (lf 132505178595533)) (lf 3342687)) (node (node (lf 385031) (lf 8264979113515059462196) (lf 385031) (lf 385031)) (node (lf 35737416622125) (lf 1103472077786349576) (lf 35737416622125) (lf 35737416622125)) (node (lf 1892579) (lf 7231979454286396899370) (lf 1892579) (lf 1892579)) (lf 918839882200645643)) (node (node (lf 7822122132367603810436) (lf 112155286896694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 32438948806682) (lf 16443179102) (lf 32438948806682) (lf 32438948806682)) (lf 62129856913489) (lf 810731500642664472)) (node (node (lf 6375596055) (lf 9150666026733141884986) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 693631315408535564) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3318163) (lf 8412724187497681911832))) (node (node (node (lf 13221601413) (lf 864785690750533676) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1117004866230616140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704925204) (lf 7674611231267590848538) (lf 5704925204) (lf 5704925204)) (lf 1116976278524854279)) (node (node (lf 5435957261) (lf 8265060178308352278580) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 134702523580428) (lf 106114751766673) (lf 106114751766673)) (node (lf 134155788124324) (lf 114361558171728) (lf 134155788124324) (lf 134155788124324)) (lf 112158642372619)) (node (node (lf 101715094446217) (lf 1026937269984591926) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251522628260181950494) (lf 7010429355525432049672) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140753663295664) (lf 1008889885857595416)) (node (node (lf 2885984291) (lf 9150539929242110165056) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 1071957875780075532) (lf 13893214411) (lf 13893214411)) (lf 3260687) (lf 9150359765465805717532))) (node (node (node (lf 10268844169) (lf 864785694911365164) (lf 10268844169) (lf 10268844169)) (node (lf 24741830492172) (lf 8412724223781565628506) (lf 24741830492172) (lf 24741830492172)) (node (lf 1794139) (lf 101166881308704) (lf 1794139) (lf 1794139)) (lf 1116978477548142603)) (node (node (lf 1812111379) (lf 981883683269722164) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 134704133701654) (lf 12550824083) (lf 12550824083)) (lf 66527500755017) (lf 125352782102539)) (node (node (lf 102815008776339) (lf 1117018059967332406) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744817) (lf 101164197330952) (lf 141300197744817) (lf 141300197744817)) (lf 8523817079) (lf 7822284261949826400280)) (node (node (lf 55528894341157) (lf 8855473088855513284672) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 936830091722489876) (lf 114912724082829) (lf 114912724082829)) (lf 3211553) (lf 981870486713974812)))) (node (node (node (node (lf 155659) (lf 8043735265026314502172) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 1026943867054456904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1958095) (lf 6979584022) (lf 1958095) (lf 1958095)) (lf 3178821)) (node (node (lf 774704907479523460) (lf 9150620983040286703660) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449600047) (lf 9150666049822886068324) (lf 7449600047) (lf 7449600047)) (node (lf 6510215200) (lf 828759099599880230) (lf 6510215200) (lf 6510215200)) (lf 123151745204235)) (node (node (lf 99516071190675) (lf 1026922976333217846) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 134701315325990) (lf 12953526453) (lf 12953526453)) (lf 69826438291535) (lf 6862963498122637312024)) (node (node (lf 10537353364) (lf 9150503897146556252218) (lf 10537353364) (lf 10537353364)) (node (lf 97926090784102505085681668) (lf 666609716973174796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826371108926) (lf 9150503878454858579992))) (node (node (node (lf 4630585349) (lf 1026906485403975708) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 9150539935839179931724) (lf 11879620745) (lf 11879620745)) (node (lf 132505178579089) (lf 130854232637462) (lf 132505178579089) (lf 132505178579089)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 8043645206227906461748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 134702523547656) (lf 62126769446929) (lf 62126769446929)) (node (lf 1859747) (lf 1071957878195994672) (lf 1859747) (lf 1859747)) (lf 1035933474257109003)) (node (node (lf 7822230220957885309060) (lf 126450682888246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 102816351084699) (lf 134702925938750) (lf 102816351084699) (lf 102816351084699)) (lf 62129789796432) (lf 8264952076524132401176)) (node (node (lf 35736342749209) (lf 1035933474257174592) (lf 35736342749209) (lf 35736342749209)) (node (lf 1695939) (lf 738667311682322444) (lf 1695939) (lf 1695939)) (lf 3227913) (lf 8486529178191163850776))) (node (node (node (lf 7231862348606289805445) (lf 981879282806997036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 9150593983432754987092) (lf 11611234467) (lf 11611234467)) (node (lf 134154714382484) (lf 882806692369694746) (lf 134154714382484) (lf 134154714382484)) (lf 810733698323546123)) (node (node (lf 3288604689) (lf 8043735278220454035508) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 134699570495500) (lf 16174817457) (lf 16174817457)) (node (lf 4353927054535982596134) (lf 8781532989073698357310) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1008926169741606923)) (node (node (lf 101165338624136) (lf 116556688949302) (lf 101165338624136) (lf 101165338624136)) (node (lf 105565935583406) (lf 936823494652641288) (lf 105565935583406) (lf 105565935583406)) (lf 811091) (lf 1116976278525100056)) (node (node (lf 11476967587) (lf 8855419045659984740416) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 855760901994168332) (lf 14698504387) (lf 14698504387)) (lf 3162391) (lf 8043591149838238384156))) (node (node (node (lf 352267) (lf 94566456295468) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8855464095949909688410) (lf 95119232770189) (lf 95119232770189)) (node (lf 51683154018330) (lf 114361557975072) (lf 51683154018330) (lf 51683154018330)) (lf 981879282806915083)) (node (node (lf 5570224147) (lf 9150593965840568942644) (lf 5570224147) (lf 5570224147)) (node (lf 3557179412) (lf 1103489671180615706) (lf 3557179412) (lf 3557179412)) (lf 66528037642313) (lf 1117024657037197323)) (node (node (lf 837756402579759250) (lf 1117024657037197366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140750441922736) (lf 7674701293364533772296) (lf 140750441922736) (lf 140750441922736)) (lf 8523800631) (lf 8486367048604578218008)) (node (node (lf 11611185315) (lf 1080969472141819968) (lf 11611185315) (lf 11611185315)) (node (lf 936861435992506508) (lf 855785094202769428) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227941) (lf 7084387479601361141788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1080989262411497544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 53331750395977) (lf 936839987327189014) (lf 53331750395977) (lf 53331750395977)) (lf 3178833)) (node (node (lf 918828892453707908) (lf 918833285130797108) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040468655) (lf 1080990362862747750) (lf 16040468655) (lf 16040468655)) (node (lf 6913040483) (lf 936849888703545382) (lf 6913040483) (lf 6913040483)) (lf 864793387331960843)) (node (node (lf 86321931657349) (lf 918839882200645686) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 1103489672657010736) (lf 12953526425) (lf 12953526425)) (lf 110621361578709332299202606) (lf 8043555118842196099096)) (node (node (lf 1302559) (lf 9150566947541339553850) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 6125012663782550487052) (lf 125907840311491) (lf 125907840311491)) (lf 17248952545) (lf 8486457120597125791768))) (node (node (node (lf 4630683653) (lf 1116978477951549468) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 9150593979034708475980) (lf 96768164659336) (lf 96768164659336)) (node (lf 1080978823360118928) (lf 1071971067906097174) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3252619)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1103496267042521096) (lf 11879702701) (lf 11879702701)) (node (lf 57181383442500) (lf 936853188446388286) (lf 57181383442500) (lf 57181383442500)) (lf 125351037042695)) (node (node (lf 10256632915856606773254) (lf 954875276826345526) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816283967642) (lf 134703328591940) (lf 102816283967642) (lf 102816283967642)) (lf 141303419363537) (lf 9150395792063801491480)) (node (node (lf 53330676293661) (lf 8855355995265201438784) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 7010528436916257636364) (lf 57729796874309) (lf 57729796874309)) (lf 3178765) (lf 8855473066865280729112))) (node (node (node (lf 1122313) (lf 837764093523214380) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 9150611997831264501844) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 2040033) (lf 855768598575562778) (lf 2040033) (lf 2040033)) (lf 85766739034123)) (node (node (lf 11879456909) (lf 8855392017465150701620) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1103473178103300116) (lf 3691421747) (lf 3691421747)) (node (lf 15504007335) (lf 936856481612562500) (lf 15504007335) (lf 15504007335)) (lf 119855223881735)) (node (node (lf 85232590957988797898440714) (lf 1117012562409111606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015844126878) (lf 855758700152094728) (lf 105015844126878) (lf 105015844126878)) (lf 2007267) (lf 7822257240352062128152)) (node (node (lf 12013854883) (lf 8486511185782886891584) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 101165002047508) (lf 44535388921869) (lf 44535388921869)) (lf 3293463) (lf 8855247889082935050268))) (node (node (node (lf 80999653353768227677749252) (lf 8486421102795223040044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 1117012562812010586) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698496154) (lf 882809985133166624) (lf 14698496154) (lf 14698496154)) (lf 1116987273641295883)) (node (node (lf 97866870849683) (lf 1026919679543509044) (lf 97866870849683) (lf 97866870849683)) (node (lf 101716973740181) (lf 134704133701664) (lf 101716973740181) (lf 101716973740181)) (lf 16040878283) (lf 6641530511643681980440)) (node (node (lf 981886983952621714) (lf 7822284280641524072506) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1614019) (lf 666609712141336588) (lf 1614019) (lf 1614019)) (lf 8121139304) (lf 918817891968155672)) (node (node (lf 125905692565667) (lf 1035940071326974024) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 7231979442191768993812) (lf 1695823) (lf 1695823)) (lf 3260711) (lf 864776895194464284)))) (node (node (node (node (lf 1335443) (lf 8855419025868775440412) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 1117019159478976584) (lf 126455515504802) (lf 126455515504802)) (node (lf 101553310987325458780586000) (lf 855777391849848854) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3342673)) (node (node (lf 90119) (lf 1026919677798301748) (lf 90119) (lf 90119)) (node (lf 12819226791) (lf 1103463281693196296) (lf 12819226791) (lf 12819226791)) (node (lf 15504023779) (lf 7231979452087373643814) (lf 15504023779) (lf 15504023779)) (lf 1035930175722176523)) (node (node (lf 117108525670533) (lf 1026926274868150326) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 134702926594110) (lf 1531963) (lf 1531963)) (lf 16040911055) (lf 774702707247513624)) (node (node (lf 6375612447) (lf 9150611983537613340730) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 7010456379322219577356) (lf 125907840311429) (lf 125907840311429)) (lf 3162371) (lf 8265123213309972791320))) (node (node (node (lf 11074084997) (lf 8043591158634331406380) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8855473095452583051340) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7231862351899992031258) (lf 6107603027) (lf 6107603027)) (lf 954846689523597323)) (node (node (lf 1187857) (lf 1035926877187407924) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1103463281961631756) (lf 16174686383) (lf 16174686383)) (node (lf 125909316706469) (lf 107764488323140) (lf 125909316706469) (lf 125909316706469)) (lf 1008918473160097803)) (node (node (lf 18143619768329) (lf 1117004865827602486) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 16442523742) (lf 35738356211759) (lf 35738356211759)) (lf 140753663541456) (lf 83567715991576)) (node (node (lf 87045020344130017658339344) (lf 8265096213702441074752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57179973951556) (lf 855785093665898508) (lf 57179973951556) (lf 57179973951556)) (lf 3293453) (lf 1080947481909264408))) (node (node (node (lf 9740205138888510980100) (lf 7527136367765052981292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 1035944470984310868) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101239449) (lf 8781587012478017601562) (lf 15101239449) (lf 15101239449)) (lf 1026906483658555403)) (node (node (lf 14027202705) (lf 8412697181293080428596) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1103496267847827476) (lf 12550840499) (lf 12550840499)) (lf 66527500755045) (lf 1080987063388209163)) (node (node (lf 120407194837147) (lf 1117015860944044086) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362584096) (lf 828753600028393480) (lf 4362584096) (lf 4362584096)) (lf 2040053) (lf 8855274908481676066840)) (node (node (lf 8338730055520019054755) (lf 8486529200181396406336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43985633099788) (lf 7010456383720266088468) (lf 43985633099788) (lf 43985633099788)) (lf 3244315) (lf 864776894657511452))) (node (node (node (lf 95117487743109) (lf 8265096202707324796972) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 8855473106447699329120) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701855) (lf 828753601907441700) (lf 69825498701855) (lf 69825498701855)) (lf 981883680853491719)) (node (node (lf 46731190542357) (lf 9150666023434607001652) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 1103478676735262756) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15973761226) (lf 8043483061248158040088)) (node (node (lf 15944730714125) (lf 8486367067296275890234) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 6124985642184786214924) (lf 1859779) (lf 1859779)) (lf 17249018041) (lf 1035911484024619032)) (node (node (lf 15369347237) (lf 1008922871206674504) (lf 15369347237) (lf 15369347237)) (node (lf 6375989323) (lf 7674755343157132083220) (lf 6375989323) (lf 6375989323)) (lf 3195179) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 155653) (lf 1116978477548503068) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 1026940568519524424) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730831) (lf 12348293142) (lf 16040730831) (lf 16040730831)) (lf 3309873)) (node (node (lf 112710479093893) (lf 9150593961442522431532) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 8855473108646722584676) (lf 4228243499) (lf 4228243499)) (node (lf 53332689952801) (lf 855774096133701668) (lf 53332689952801) (lf 53332689952801)) (lf 105557411676171)) (node (node (lf 83418980732527781374738436) (lf 954865381221548086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 531458844581576742) (lf 134701181108260) (lf 531458844581576742) (lf 531458844581576742)) (lf 1957999) (lf 702645113209454616)) (node (node (lf 17594132365324) (lf 1080966172667084858) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505183301) (lf 7231790286609372577804) (lf 55530505183301) (lf 55530505183301)) (lf 69826908110942) (lf 8265060162915189489688))) (node (node (node (lf 872488965) (lf 1008892086894460956) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 8265096220299510841420) (lf 11879637129) (lf 11879637129)) (node (lf 132506252353743) (lf 104465953177622) (lf 132506252353743) (lf 132506252353743)) (lf 3162467)) (node (node (lf 385055) (lf 9150422829054728552500) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 1103473177297993736) (lf 62126769446959) (lf 62126769446959)) (node (lf 15504007363) (lf 7453340383171314171946) (lf 15504007363) (lf 15504007363)) (lf 954868679756480523)) (node (node (lf 7822230220957885309074) (lf 116553870278710) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911276715) (lf 16443179112) (lf 105015911276715) (lf 105015911276715)) (lf 62129856913457) (lf 7527082313574408159256)) (node (node (lf 6375858207) (lf 1116994970625966138) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 8781343810401557757964) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3350935) (lf 8855446045267516456984))) (node (node (node (lf 11074183301) (lf 94562832269356) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9150566961834990714964) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734747664404) (lf 765696605356900378) (lf 46734747664404) (lf 46734747664404)) (lf 1116976278524854283)) (node (node (lf 2214731785) (lf 8855355988668131672116) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1103489670241091596) (lf 132504104607917) (lf 132504104607917)) (node (lf 1892455) (lf 130854232637544) (lf 1892455) (lf 1892455)) (lf 1035944469373550603)) (node (node (lf 10268876937) (lf 1035944469373550646) (lf 10268876937) (lf 10268876937)) (node (lf 106115691405487) (lf 7674512142180183867400) (lf 106115691405487) (lf 106115691405487)) (lf 974947) (lf 1026904284635512856)) (node (node (lf 2886000675) (lf 954868682575216704) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 7231979437793722482700) (lf 13758980291) (lf 13758980291)) (lf 3293455) (lf 810733698457960476))) (node (node (node (lf 83572548509828) (lf 918828887084433452) (lf 83572548509828) (lf 83572548509828)) (node (lf 26391299260428) (lf 9150593986731289870426) (lf 26391299260428) (lf 26391299260428)) (node (lf 52232909840411) (lf 104465953177632) (lf 52232909840411) (lf 52232909840411)) (lf 85770362912779)) (node (node (lf 3422724115) (lf 8412724202890844700724) (lf 3422724115) (lf 3422724115)) (node (lf 837768498751226002) (lf 16442441750) (lf 837768498751226002) (lf 837768498751226002)) (lf 66528037642341) (lf 1080990361923141643)) (node (node (lf 120407194820755) (lf 125352782102582) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197695665) (lf 101164197412872) (lf 141300197695665) (lf 141300197695665)) (lf 8121147495) (lf 8043645190834743672856)) (node (node (lf 10773132750418740527108) (lf 9150620994035402981440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 81370840039444) (lf 112713566560397) (lf 112713566560397)) (lf 3244321) (lf 1026906483658768412)))) (node (node (node (node (lf 286731) (lf 8412670146501176623132) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1117015860944044104) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 936838887815544854) (lf 1712209) (lf 1712209)) (lf 3195205)) (node (node (lf 918820095555379332) (lf 9150666019036560490540) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702699) (lf 1080989263351119972) (lf 11879702699) (lf 11879702699)) (node (lf 17248821457) (lf 855785095410728998) (lf 17248821457) (lf 17248821457)) (lf 131948911968267)) (node (node (lf 99516339626131) (lf 1035930175722176566) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288703129) (lf 1103478677137915946) (lf 106115288703129) (lf 106115288703129)) (lf 69826438291503) (lf 774702703623634968)) (node (node (lf 10537353356) (lf 9150539925943575281722) (lf 10537353356) (lf 10537353356)) (node (lf 97926681079912863791333380) (lf 666609717644263436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17249018097) (lf 8043735262827291246616))) (node (node (node (lf 1409392645) (lf 9150620974244193681436) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 954875279644983372) (lf 12416491657) (lf 12416491657)) (node (lf 132506252353681) (lf 104460584468502) (lf 132506252353681) (lf 132506252353681)) (lf 3309935)) (node (node (lf 1302673) (lf 8265006135112823734324) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1103486371437723656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1876069) (lf 7453340386469849055280) (lf 1876069) (lf 1876069)) (lf 1080969471201902603)) (node (node (lf 84022336846697872777953286) (lf 131948912115766) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454634) (lf 1103492972534120516) (lf 104466155454634) (lf 104466155454634)) (lf 62129789796400) (lf 8412526029114077249560)) (node (node (lf 53330676293663) (lf 1116998268757803072) (lf 53330676293663) (lf 53330676293663)) (node (lf 1892547) (lf 828753600296828940) (lf 1892547) (lf 1892547)) (lf 3260681) (lf 8855464059666025971736))) (node (node (node (lf 73735) (lf 1116987273641377836) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 1008922873220038740) (lf 12550774955) (lf 12550774955)) (node (lf 1843413) (lf 909828290133966874) (lf 1843413) (lf 1843413)) (lf 85765531074571)) (node (node (lf 5436088337) (lf 8265096207105371308084) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 134700106694676) (lf 16174686353) (lf 16174686353)) (node (lf 495453140528414758) (lf 936853183077679166) (lf 495453140528414758) (lf 495453140528414758)) (lf 1035947767908483083)) (node (node (lf 1269787) (lf 1008926169741606966) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 74773770190856) (lf 105565935583390) (lf 105565935583390)) (lf 811059) (lf 83571339870232)) (node (node (lf 12013838499) (lf 9150566950839874437184) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300482) (lf 909804096851623948) (lf 981897982156300482) (lf 981897982156300482)) (lf 3211543) (lf 8264952078723155656732))) (node (node (node (lf 614411) (lf 7822338316140471222316) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 9150612001129799385178) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033282596890) (lf 12348801056) (lf 50033282596890) (lf 50033282596890)) (lf 1008900880973791243)) (node (node (lf 10403094675) (lf 1008905281033994292) (lf 10403094675) (lf 10403094675)) (node (lf 29140413874196) (lf 134700510019610) (lf 29140413874196) (lf 29140413874196)) (lf 13282196226605860044900) (lf 131949851967499)) (node (node (lf 981871590655615122) (lf 131949851967542) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140750441873584) (lf 855758702970912776) (lf 140750441873584) (lf 140750441873584)) (lf 7986798647) (lf 8855301930079440338968)) (node (node (lf 12148056227) (lf 1116998269160849472) (lf 12148056227) (lf 12148056227)) (node (lf 114362968260748) (lf 936849887495585812) (lf 114362968260748) (lf 114362968260748)) (lf 3162407) (lf 837755297430192156)))) (node (node (node (node (lf 1204357) (lf 954848891365916700) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1117018059967332424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 91266444738582) (lf 62127843418185) (lf 62127843418185)) (lf 3211601)) (node (node (lf 139275) (lf 954862082686631988) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1117019159881777254) (lf 11745452199) (lf 11745452199)) (node (lf 6778806339) (lf 101166210596902) (lf 6778806339) (lf 6778806339)) (lf 918836583665713163)) (node (node (lf 99516339658901) (lf 954868679756480566) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711688377) (lf 1103496269726875696) (lf 16711688377) (lf 16711688377)) (lf 16175194343) (lf 8264916047727113371672)) (node (node (lf 2214846491) (lf 8412724206189379584058) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 6272586616372495335436) (lf 125908377182403) (lf 125908377182403)) (lf 17248952513) (lf 8855392002071987912728))) (node (node (node (lf 4630814725) (lf 810742495758942252) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 8486529206778466173004) (lf 101166211170440) (lf 101166211170440)) (node (lf 8855446076609906966672) (lf 765696601867157530) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3187075)) (node (node (lf 1695903) (lf 918833285130944564) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 134699301978120) (lf 106114751783085) (lf 106114751783085)) (node (lf 57181383442468) (lf 104465953521726) (lf 57181383442468) (lf 57181383442468)) (lf 125351037042699)) (node (node (lf 1253401) (lf 1008918473160097846) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1103512763743715396) (lf 1564735) (lf 1564735)) (lf 141303419363505) (lf 810731504266543128)) (node (node (lf 35736342700049) (lf 9150503900445091135552) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 7453250294686092181516) (lf 44535120437257) (lf 44535120437257)) (lf 3195149) (lf 9150620972045170425880))) (node (node (node (lf 40133852274697) (lf 9150422824656682041388) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 1026937271729553492) (lf 1417261) (lf 1417261)) (node (lf 1843353) (lf 882790196339834906) (lf 1843353) (lf 1843353)) (lf 918820090991050763)) (node (node (lf 14026940557) (lf 9150539922645040398388) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1103478675661520916) (lf 3959857203) (lf 3959857203)) (lf 16040911015) (lf 119855223881739)) (node (node (lf 85232590957989897410068490) (lf 119855223881782) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 882780298318970888) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 8264979098121896673304)) (node (node (lf 15235080355) (lf 8855446067257749012544) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 936830091722407956) (lf 42336231399437) (lf 42336231399437)) (lf 3326231) (lf 9150395794262824747036))) (node (node (node (lf 81000833945388945089052676) (lf 8855355984270085161004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 8855464099248444571744) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698496154) (lf 104460584468512) (lf 14698496154) (lf 14698496154)) (lf 94566456066059)) (node (node (lf 1220629) (lf 8855473082258443518004) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 16442441760) (lf 99517816152213) (lf 99517816152213)) (lf 16040878251) (lf 702645108377616408)) (node (node (lf 1286173) (lf 8043645209526441345082) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 8121139304) (lf 954846689523990552)) (node (node (lf 125906229436579) (lf 1080976068271767624) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465227) (lf 7674701299961603538964) (lf 5436465227) (lf 5436465227)) (lf 3309863) (lf 7822284264148849655836)))) (node (node (node (node (lf 1597587) (lf 9150566931048665137180) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 126452293746760) (lf 11879637157) (lf 11879637157)) (node (lf 101553901350691461298487312) (lf 101166881308694) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3162463)) (node (node (lf 253963) (lf 1035926877187260468) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 134699301388296) (lf 16040452263) (lf 16040452263)) (node (lf 1876195) (lf 855775195645329446) (lf 1876195) (lf 1876195)) (lf 1080966172666970123)) (node (node (lf 117110136348821) (lf 1035933474257109046) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293674) (lf 134703329247300) (lf 34088820293674) (lf 34088820293674)) (lf 16040911023) (lf 810731499434704920)) (node (node (lf 2080595991) (lf 1026922978078392378) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 7453178237092054122508) (lf 125908377182341) (lf 125908377182341)) (lf 3195139) (lf 8412697165899917639704))) (node (node (node (lf 13221568645) (lf 8264952087519248678956) (lf 13221568645) (lf 13221568645)) (node (lf 25841543503907) (lf 9150621000632472748108) (lf 25841543503907) (lf 25841543503907)) (node (lf 1744981) (lf 828753601236353050) (lf 1744981) (lf 1744981)) (lf 981868287690473483)) (node (node (lf 1140957193) (lf 1080962874132201524) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1103472078054785036) (lf 12953460909) (lf 12953460909)) (node (lf 134155788370116) (lf 107764488405060) (lf 134155788370116) (lf 134155788370116)) (lf 1035940071326973963)) (node (node (lf 18143619751945) (lf 112158642372662) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 134706147213416) (lf 69823350956087) (lf 69823350956087)) (lf 140753663541424) (lf 918817891968008216)) (node (node (lf 87046200935750735069642768) (lf 8412670166292385923136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 936849886958714892) (lf 1663051) (lf 1663051)) (lf 3162383) (lf 1116976278928293912))) (node (node (node (lf 9740205143287027277830) (lf 7822284272944942678060) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 9150666041026793046100) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711852185) (lf 1071941381092261914) (lf 16711852185) (lf 16711852185)) (lf 1035913683047514123)) (node (node (lf 936845489248239752) (lf 8486484157588052852788) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170915) (lf 134700107366420) (lf 12148170915) (lf 12148170915)) (lf 57731273498697) (lf 1117015860944044043)) (node (node (lf 102814874558611) (lf 123153758814262) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362469408) (lf 855785093397463048) (lf 4362469408) (lf 4362469408)) (lf 2007269) (lf 9150422813661565763608)) (node (node (lf 1351717) (lf 8855464081656258527296) (lf 1351717) (lf 1351717)) (node (lf 42336164282380) (lf 101165002129428) (lf 42336164282380) (lf 42336164282380)) (lf 3277083) (lf 85766739247132))) (node (node (node (lf 95118293082253) (lf 9150539918246993887276) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 9150621011627589025888) (lf 3288719399) (lf 3288719399)) (node (lf 69825364451407) (lf 765702103586127908) (lf 69825364451407) (lf 69825364451407)) (lf 1116991671687872519)) (node (node (lf 46732801155093) (lf 1080962875072053300) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 134702523777060) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15973761194) (lf 8412417942723020161048)) (node (node (lf 18143888187405) (lf 9150449853951027707962) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (lf 140754200461496) (lf 1080947480969412632)) (node (node (lf 12148056197) (lf 1026937269984591944) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 936830092662407188) (lf 7449731147) (lf 7449731147)) (lf 3309867) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 286725) (lf 85770363273244) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 1117012562409111624) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 107756703186966) (lf 1695947) (lf 1695947)) (lf 3162431)) (node (node (lf 112711552835717) (lf 1008900882987483180) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 9150621013826612281444) (lf 4228243495) (lf 4228243495)) (node (lf 6510329936) (lf 936838889426518052) (lf 6510329936) (lf 6510329936)) (lf 116553870131211)) (node (node (lf 83418980840616371656237060) (lf 981886979388424246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 531458844581576726) (lf 134702523793446) (lf 531458844581576726) (lf 531458844581576726)) (lf 69826572574823) (lf 6641602569237720039448)) (node (node (lf 86322065875085) (lf 1116994970222919738) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 7453151215494289850380) (lf 55531042054213) (lf 55531042054213)) (lf 69826908110910) (lf 8412634115505134338072))) (node (node (node (lf 1409359877) (lf 8855464061865049227292) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 8486457149184428113996) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353741) (lf 114361557975062) (lf 132506252353741) (lf 132506252353741)) (lf 3309929)) (node (node (lf 647199) (lf 864790089333997620) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 1103475376321282056) (lf 35737416605713) (lf 35737416605713)) (node (lf 15504007331) (lf 855777394668585002) (lf 15504007331) (lf 15504007331)) (lf 981890277923356683)) (node (node (lf 7822230218758660702340) (lf 123151745351734) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 134706147819630) (lf 105015911276699) (lf 105015911276699)) (lf 62129856716849) (lf 7822230218754297856024)) (node (node (lf 12819095707) (lf 954868679756546112) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 101164465258508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3178761) (lf 9150593950447406153752))) (node (node (node (lf 13221666949) (lf 918828887084285996) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 981901275455766612) (lf 11745468587) (lf 11745468587)) (node (lf 5704810516) (lf 7674638252865355120666) (lf 5704810516) (lf 5704810516)) (lf 83571339624459)) (node (node (lf 3288473609) (lf 9150503893848021368884) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1103496267310956556) (lf 132503030833297) (lf 132503030833297)) (node (lf 61029942616103) (lf 7674728344649111994430) (lf 61029942616103) (lf 61029942616103)) (lf 1117009263874179083)) (node (node (lf 12416393365) (lf 1080980466318344246) (lf 12416393365) (lf 12416393365)) (node (lf 106115691405471) (lf 666607518621007880) (lf 106115691405471) (lf 106115691405471)) (lf 974931) (lf 1035911484024471576)) (node (node (lf 3422904355) (lf 8265123235300205346880) (lf 3422904355) (lf 3422904355)) (node (lf 14698520779) (lf 7453340366678639755276) (lf 14698520779) (lf 14698520779)) (lf 3326223) (lf 7084360458003596869660))) (node (node (node (lf 106507) (lf 1026915279751938092) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1008926171754922074) (lf 97318390292645) (lf 97318390292645)) (node (lf 51683154083914) (lf 107764488110112) (lf 51683154083914) (lf 51683154083914)) (lf 837764092583575563)) (node (node (lf 5570207763) (lf 8486511179185817124916) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 16442523670) (lf 1482805) (lf 1482805)) (lf 62129454227529) (lf 1117019159478976523)) (node (node (lf 120409073901723) (lf 1117019159478976566) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115624272048) (lf 1071957875511640072) (lf 106115624272048) (lf 106115624272048)) (lf 8121147447) (lf 8265006119719660945432)) (node (node (lf 10773348923200854310916) (lf 1035933475868033088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 828753600833699860) (lf 114912724033677) (lf 114912724033677)) (lf 3277089) (lf 1116978477548355612)))) (node (node (node (node (lf 286739) (lf 8486457122796149047324) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 123153758814280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750412361) (lf 792724797103849494) (lf 53331750412361) (lf 53331750412361)) (lf 3195211)) (node (node (lf 918828891648401540) (lf 1116987274044571692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702695) (lf 1117018060370149476) (lf 11879702695) (lf 11879702695)) (node (lf 17181712592) (lf 882806693175001126) (lf 17181712592) (lf 17181712592)) (lf 136347495350283)) (node (node (lf 117108525670547) (lf 1116994970222805046) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 1103489672254357546) (lf 12416622745) (lf 12416622745)) (lf 13503521126143398363182) (lf 7527046284777389129752)) (node (node (lf 86321998758028) (lf 954865384040333370) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681115941660810297348) (lf 8781316788803793485836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17249018081) (lf 8265096191712208519192))) (node (node (node (lf 2483134469) (lf 1035913684658733084) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 9150566957436944203852) (lf 12416589961) (lf 12416589961)) (node (lf 1080987069898670284) (lf 107759119400982) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3342703)) (node (node (lf 1433745) (lf 8486367063997741006900) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 1103489669972656136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 57731139264581) (lf 855780693203468336) (lf 57731139264581) (lf 57731139264581)) (lf 1116998268757737483)) (node (node (lf 10256524826167014998022) (lf 136347495497782) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155454618) (lf 1103496271069052996) (lf 104466155454618) (lf 104466155454618)) (lf 62129789599792) (lf 8486313005409049673752)) (node (node (lf 35736342732825) (lf 105561572573248) (lf 35736342732825) (lf 35736342732825)) (node (lf 1892559) (lf 7453232280287582666764) (lf 1892559) (lf 1892559)) (lf 3293449) (lf 9150611964845915668504))) (node (node (node (lf 188423) (lf 94566456148012) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 8486529211176512684116) (lf 12550791339) (lf 12550791339)) (node (lf 2040021) (lf 936849887898239002) (lf 2040021) (lf 2040021)) (lf 837755296490422283)) (node (node (lf 5436219409) (lf 8412670159695316156468) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 134700106776596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 531485236149411878) (lf 8781587032269226901566) (lf 531485236149411878) (lf 531485236149411878)) (lf 1080983764853276683)) (node (node (lf 50031738724379) (lf 1026940568519524406) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 828747002958528520) (lf 864796144299262110) (lf 864796144299262110)) (lf 679987) (lf 7084387477402337886232)) (node (node (lf 15235063971) (lf 981890280339488832) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 8781559983183671934988) (lf 1679437) (lf 1679437)) (lf 3227927) (lf 8412526031313100505116))) (node (node (node (lf 1155085) (lf 8265060173910305767468) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 9150621008329054142554) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794250) (lf 12348882976) (lf 1794250) (lf 1794250)) (lf 1035922479140667403)) (node (node (lf 12013707411) (lf 8855464075059188760628) (lf 12013707411) (lf 12013707411)) (node (lf 3557064724) (lf 16443179040) (lf 3557064724) (lf 3557064724)) (lf 13282160193960349040712) (lf 136347898544139)) (node (node (lf 981886983952629915) (lf 136347898544182) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1597507) (lf 8781505937789120135176) (lf 1597507) (lf 1597507)) (lf 13798732086666477748278) (lf 9150449835259330035736)) (node (node (lf 15369281699) (lf 954875276826345544) (lf 15369281699) (lf 15369281699)) (node (lf 112713499443340) (lf 101165002637332) (lf 112713499443340) (lf 112713499443340)) (lf 3211559) (lf 9150422815860589019164)))) (node (node (node (node (lf 1335429) (lf 8265123215508996046876) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 125352782102600) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 1071947978161569814) (lf 62128917192781) (lf 62128917192781)) (lf 3244369)) (node (node (lf 385041) (lf 981883680853508148) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1117024657439916144) (lf 12819226795) (lf 12819226795)) (node (lf 6778806307) (lf 101166210678822) (lf 6778806307) (lf 6778806307)) (lf 954865381221548043)) (node (node (lf 99516071190661) (lf 981890277923356726) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 134701986332720) (lf 16711622809) (lf 16711622809)) (lf 16175194319) (lf 8412490000317058220056)) (node (node (lf 2214846487) (lf 9150593969139103825978) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 6493947545257412608012) (lf 125908377247941) (lf 125908377247941)) (lf 17248821441) (lf 9150539907251877609496))) (node (node (node (lf 9463472261) (lf 7527082324569524437036) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 8855464088253328293964) (lf 101166882275464) (lf 101166882275464)) (node (lf 1080987069898670224) (lf 101165404782618) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3219847)) (node (node (lf 1695919) (lf 1008905279020531764) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 134699302060040) (lf 132503030849709) (lf 132503030849709)) (node (lf 55531914428452) (lf 909834889216999492) (lf 55531914428452) (lf 55531914428452)) (lf 136347495497735)) (node (node (lf 18143619768341) (lf 1035940071326974006) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 134704133898320) (lf 35738356244535) (lf 35738356244535)) (lf 132507191877809) (lf 837753097467379736)) (node (node (lf 53330676293657) (lf 918839885556187200) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729259970569) (lf 765688909446594572) (lf 57729259970569) (lf 57729259970569)) (lf 3244301) (lf 1035911485635477528))) (node (node (node (lf 9739988966106397196292) (lf 837764097147093036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8855473099850629562452) (lf 26941055131685) (lf 26941055131685)) (node (lf 2039961) (lf 936833391197290522) (lf 2039961) (lf 2039961)) (lf 981870486713761803)) (node (node (lf 11879456905) (lf 954862085505450036) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 134702523645972) (lf 3557187619) (lf 3557187619)) (lf 130857387704486) (lf 1026943867054456843)) (node (node (lf 87421711769747) (lf 1026943867054456886) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 936823494652723208) (lf 35738356162593) (lf 35738356162593)) (lf 1859763) (lf 8412553050711841521688)) (node (node (lf 12013887651) (lf 9150593972437638709312) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 81370839957524) (lf 44535388872717) (lf 44535388872717)) (lf 3162395) (lf 810733703289798684))) (node (node (node (lf 81000834017446539126980612) (lf 9150503889449974857772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 9150612004428334268512) (lf 96768634421388) (lf 96768634421388)) (node (lf 69825498701915) (lf 936856480001851424) (lf 69825498701915) (lf 69825498701915)) (lf 837768490630152203)) (node (node (lf 46732801122323) (lf 9150620987438333214772) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 16442523680) (lf 101716973625493) (lf 101716973625493)) (lf 16040681643) (lf 7084252369413516525592)) (node (node (lf 18143888236565) (lf 8265006138411358617658) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 666609712812425228) (lf 15235326147) (lf 15235326147)) (lf 991350) (lf 1008889885857742872)) (node (node (lf 12148121765) (lf 1117004865827602504) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 855765300040679444) (lf 6376005711) (lf 6376005711)) (lf 3326247) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597603) (lf 8412724189696705167388) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 1117024657037197384) (lf 12416508069) (lf 12416508069)) (node (lf 101553901350691461298454544) (lf 909823886718533654) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277151)) (node (node (lf 385035) (lf 1116991671687888948) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1103466580228128776) (lf 16040583343) (lf 16040583343)) (node (lf 15369789635) (lf 792726999885283370) (lf 15369789635) (lf 15369789635)) (lf 1116994970222805003)) (node (node (lf 117110136283269) (lf 1116998268757737526) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820293658) (lf 134703731900490) (lf 34088820293658) (lf 34088820293658)) (lf 1080995317645164718) (lf 6862999526919656341528)) (node (node (lf 6375596059) (lf 9150620990736868098106) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 7674539165976971395084) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 3252619) (lf 9150566928849641881624))) (node (node (node (lf 10000375941) (lf 9150395803058917769260) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 9150666036628746534988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 828755800259641370) (lf 46734814781461) (lf 46734814781461)) (lf 1008889885857349643)) (node (node (lf 2214731789) (lf 1116991671688036404) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1103475376589717516) (lf 11879686289) (lf 11879686289)) (node (lf 134155788370084) (lf 936859785516154954) (lf 134155788370084) (lf 134155788370084)) (lf 1080976068271767563)) (node (node (lf 17593863946260) (lf 981901273039798326) (lf 17593863946260) (lf 17593863946260)) (node (lf 69823216705591) (lf 5460866824533992112136) (lf 69823216705591) (lf 69823216705591)) (lf 132507124760752) (lf 954846689523843096)) (node (node (lf 87046201075363972919787536) (lf 8486457142587358347328) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 101164465766412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3211535) (lf 6641602571436743295004))) (node (node (node (lf 9731907717) (lf 8855301941074556616748) (lf 9731907717) (lf 9731907717)) (node (lf 26391299309604) (lf 1080980467258097748) (lf 26391299309604) (lf 26391299309604)) (node (lf 16711950489) (lf 101166210138144) (lf 16711950489) (lf 16711950489)) (lf 1080949679992307723)) (node (node (lf 1204243) (lf 8855419039062914973748) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 16443179030) (lf 12148170899) (lf 12148170899)) (lf 66528037642343) (lf 123153758814219)) (node (node (lf 120407060603027) (lf 1035953265466703926) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 882806691161735176) (lf 106115691389105) (lf 106115691389105)) (lf 2007253) (lf 837753102030815256)) (node (node (lf 29140078338083) (lf 9150611986836148224064) (lf 29140078338083) (lf 29140078338083)) (node (lf 43985633050636) (lf 855765297221861396) (lf 43985633050636) (lf 43985633050636)) (lf 3326235) (lf 918820090991263772))) (node (node (node (lf 112710479126669) (lf 954857687458938924) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 9150666047623862812768) (lf 4228259887) (lf 4228259887)) (node (lf 12913153249393756454942) (lf 792723701350400036) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 1116991671687872523)) (node (node (lf 46732801187861) (lf 1116991672091082804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 1103489671851704356) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15973564586) (lf 8486204919017992585240)) (node (node (lf 144131132739452940) (lf 918836583665827898) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 2105589) (lf 1116976278525247512)) (node (node (lf 15369412773) (lf 1080980466318344264) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 936830093333495828) (lf 7449862223) (lf 7449862223)) (lf 3178801) (lf 864776898818342940))))) (node (node (node (node (node (lf 548869) (lf 9150503880653881835548) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 119855223881800) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040714443) (lf 114354578259990) (lf 16040714443) (lf 16040714443)) (lf 3350935)) (node (node (lf 112711552966797) (lf 9150611975841031946284) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1035953267077333092) (lf 7449468967) (lf 7449468967)) (node (lf 6510329888) (lf 828755801064947750) (lf 6510329888) (lf 6510329888)) (lf 119852807667723)) (node (node (lf 86321931657363) (lf 1008908577555300406) (lf 86321931657363) (lf 86321931657363)) (node (lf 531458844581478422) (lf 1103489671985922086) (lf 531458844581478422) (lf 531458844581478422)) (lf 69826572574799) (lf 774702702415675416)) (node (node (lf 86321998758028) (lf 102263037689914) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 7674512144379207122956) (lf 55531042086981) (lf 55531042086981)) (lf 69826907979838) (lf 8855355973274968883224))) (node (node (node (lf 2483101701) (lf 9150611967044938924060) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 8855392030659290234956) (lf 12416589989) (lf 12416589989)) (node (lf 123709085556881) (lf 12348882966) (lf 123709085556881) (lf 123709085556881)) (lf 3342697)) (node (node (lf 647215) (lf 7822284277342989189172) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 1103478674856214536) (lf 62126769446957) (lf 62126769446957)) (node (lf 1859779) (lf 101166881767472) (lf 1859779) (lf 1859779)) (lf 1008911876090232843)) (node (node (lf 7822230220957683957892) (lf 125351037042742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 1103489673596534846) (lf 105015911211163) (lf 105015911211163)) (lf 62129454063665) (lf 8043591147639215128600)) (node (node (lf 12751986842) (lf 1026926274868215872) (lf 12751986842) (lf 12751986842)) (node (lf 1026937276964839556) (lf 855760899175350284) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3211529) (lf 1008889887871205400))) (node (node (node (lf 13221798021) (lf 954857684640120876) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8412724220483030745172) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295802005) (lf 792718203121172506) (lf 14295802005) (lf 14295802005)) (lf 774704900767711243)) (node (node (lf 5435957257) (lf 918833288486420532) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 134699570413580) (lf 12953460881) (lf 12953460881)) (node (lf 61029808365607) (lf 882809987549134910) (lf 61029808365607) (lf 61029808365607)) (lf 116556688949259)) (node (node (lf 12416393353) (lf 1117009263874179126) (lf 12416393353) (lf 12416393353)) (node (lf 864796144299262110) (lf 101164196741128) (lf 864796144299262110) (lf 864796144299262110)) (lf 974899) (lf 1080947480969265176)) (node (node (lf 11208532131) (lf 8412697187890150195264) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 7674701295563557027852) (lf 14698537163) (lf 14698537163)) (lf 3195157) (lf 810733699665920028))) (node (node (node (lf 221195) (lf 1116987273641525292) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 8486529214475047567450) (lf 97318390292621) (lf 97318390292621)) (node (lf 51683154083866) (lf 111063023042592) (lf 51683154083866) (lf 51683154083866)) (lf 918828887084204043)) (node (node (lf 1812127763) (lf 8855446060660679245876) (lf 1812127763) (lf 1812127763)) (node (lf 3557179428) (lf 134702523695130) (lf 3557179428) (lf 3557179428)) (lf 66527500738633) (lf 126452293746699)) (node (node (lf 120409073868947) (lf 126452293746742) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750441922744) (lf 7231979435594699227144) (lf 140750441922744) (lf 140750441922744)) (lf 8523800679) (lf 8412580072309605793816)) (node (node (lf 10773348927598900822020) (lf 9150666030031676768320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114362968260804) (lf 7010528441314304147476) (lf 114362968260804) (lf 114362968260804)) (lf 3195173) (lf 85770363125788)))) (node (node (node (node (lf 548883) (lf 8855392004271011168284) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 1035953265466703944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192783) (lf 101166210138134) (lf 62128917192783) (lf 62128917192783)) (lf 3342667)) (node (node (lf 918828892453732493) (lf 98960878780468) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819243183) (lf 9150666050922397696102) (lf 12819243183) (lf 12819243183)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 8456159243)) (node (node (lf 117110136283283) (lf 105557948629046) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 134702523875376) (lf 16711622837) (lf 16711622837)) (lf 13503584177088541343790) (lf 7822194189957278826520)) (node (node (lf 10537304204) (lf 8855419042361449857082) (lf 10537304204) (lf 10537304204)) (node (lf 117111747289283) (lf 909804095509020684) (lf 117111747289283) (lf 117111747289283)) (lf 17249018049) (lf 8412670144302153367576))) (node (node (node (lf 4630618117) (lf 9150666010240467468316) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 8412724216084984234060) (lf 101166882275492) (lf 101166882275492)) (node (lf 1008921229322190992) (lf 114356189265942) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162487)) (node (node (lf 1695889) (lf 8855301945472603127860) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 1103492968507588616) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 57731139018789) (lf 882809992917844030) (lf 57731139018789) (lf 57731139018789)) (lf 105561572507659)) (node (node (lf 10256632915856673923078) (lf 8456306742) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466155389082) (lf 134703328510020) (lf 104466155389082) (lf 104466155389082)) (lf 62129386946608) (lf 8855247886883911794712)) (node (node (lf 53328528777241) (lf 7822338327135587500096) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436726466) (lf 828755799320117260) (lf 15436726466) (lf 15436726466)) (lf 3326217) (lf 1026904286380720152))) (node (node (node (lf 319495) (lf 7084387488397454164012) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 8855464092651374805076) (lf 12550758563) (lf 12550758563)) (node (lf 1745049) (lf 7231979445490303877146) (lf 1745049) (lf 1745049)) (lf 864776894657298443)) (node (node (lf 9731940489) (lf 8486457135990288580660) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1103472078591655956) (lf 1466419) (lf 1466419)) (node (lf 16040911075) (lf 104460584730686) (lf 16040911075) (lf 16040911075)) (lf 1117012562409111563)) (node (node (lf 85232590831888008332066826) (lf 1080983764853276726) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 101164196823048) (lf 105565935485086) (lf 105565935485086)) (lf 64877763379250) (lf 837753098406936600)) (node (node (lf 11476983971) (lf 8412724209487914467392) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 936825695286984716) (lf 44535388921925) (lf 44535388921925)) (lf 3277079) (lf 8486313007608072929308))) (node (node (node (lf 42334217805837) (lf 8412634126500250615852) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634470564) (lf 9150666044325327929434) (lf 96768634470564) (lf 96768634470564)) (node (lf 1794202) (lf 130854232637472) (lf 1794202) (lf 1794202)) (lf 1080958476085461003)) (node (node (lf 12013756563) (lf 9150611980239078457396) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 134703328296992) (lf 101716973740197) (lf 101716973740197)) (lf 13282196226605860028488) (lf 6346382606463792283672)) (node (node (lf 981886983818403986) (lf 864793387868880954) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 936823496263729160) (lf 5033730115) (lf 5033730115)) (lf 2039929) (lf 864774699795087384)) (node (node (lf 99517413499043) (lf 981896874993221704) (lf 99517413499043) (lf 99517413499043)) (node (lf 114362968211596) (lf 101165002719252) (lf 114362968211596) (lf 114362968211596)) (lf 3227943) (lf 837755301054070812)))) (node (node (node (node (lf 1597573) (lf 8412697168098940895260) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1080990361923141704) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192777) (lf 792726996127137814) (lf 62128917192777) (lf 62128917192777)) (lf 3260753)) (node (node (lf 647185) (lf 1008905279020384308) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 1103458883646619656) (lf 16040452267) (lf 16040452267)) (node (lf 13060754226330580041762) (lf 1071957877524906022) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 981886979388424203)) (node (node (lf 99516339626117) (lf 1008911876090232886) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116998273120764056) (lf 134701986414640) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 16175194287) (lf 9150359763266782461976)) (node (node (lf 4228128799) (lf 1008908579568877626) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 828747003226963980) (lf 117111747289221) (lf 117111747289221)) (lf 1157561459784024256) (lf 954846692342661144))) (node (node (node (lf 10000343173) (lf 7822230229749414133804) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 9150611993433217990732) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080987069898653840) (lf 855768595756744730) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 864774695634010123)) (node (node (lf 113261375897744) (lf 1026919677798449204) (lf 113261375897744) (lf 113261375897744)) (node (lf 12953460911) (lf 1103512759717183496) (lf 12953460911) (lf 12953460911)) (node (lf 57181383196708) (lf 936856486981271620) (lf 57181383196708) (lf 57181383196708)) (lf 8456306699)) (node (node (lf 13745439023113) (lf 1080976068271767606) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956091) (lf 1103512764549021776) (lf 69823350956091) (lf 69823350956091)) (lf 141303419117745) (lf 864774695634255896)) (node (node (lf 53330676293649) (lf 8043735284817523802176) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874249) (lf 792710507210866700) (lf 57729796874249) (lf 57729796874249)) (lf 3260685) (lf 9150666008041444212760))) (node (node (node (lf 79791760533807327459983364) (lf 864785691287486508) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 9150621005030519259220) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950549) (lf 936833391868379162) (lf 16711950549) (lf 16711950549)) (lf 1008892084880637963)) (node (node (lf 14026940553) (lf 8265123228703135580212) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1103489670777962516) (lf 3959873587) (lf 3959873587)) (lf 62129454243941) (lf 1035951066443415563)) (node (node (lf 102815008792731) (lf 1080987063388209206) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362584112) (lf 74773770272776) (lf 4362584112) (lf 4362584112)) (lf 16376414386) (lf 8486340027006813945880)) (node (node (lf 15235113123) (lf 1008911878103760960) (lf 15235113123) (lf 15235113123)) (node (lf 43985633099844) (lf 828747003763834900) (lf 43985633099844) (lf 43985633099844)) (lf 3195163) (lf 837755296490635292))) (node (node (node (lf 86321394720901) (lf 918828890439909420) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 1026943868799320160) (lf 1433647) (lf 1433647)) (node (lf 69825498701903) (lf 114356189265952) (lf 69825498701903) (lf 69825498701903)) (lf 864790088797028363)) (node (node (lf 29139004497941) (lf 1035926878798266420) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 1103475378200330276) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15235375275) (lf 702645109585575960)) (node (node (lf 18143888236557) (lf 8412580091001303466042) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 6051198665889813790732) (lf 1663171) (lf 1663171)) (lf 991336) (lf 1026904284635660312)) (node (node (lf 11611185285) (lf 112158642372680) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 882786897804951572) (lf 7449747535) (lf 7449747535)) (lf 3162411) (lf 8412580074508629049372)))) (node (node (node (node (lf 106663500726404) (lf 8855446047466539712540) (lf 106663500726404) (lf 106663500726404)) (node (lf 11208532105) (lf 131949851967560) (lf 11208532105) (lf 11208532105)) (node (lf 123709085573325) (lf 936845484885409814) (lf 123709085573325) (lf 123709085573325)) (lf 3318163)) (node (node (lf 647179) (lf 98964502659124) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 134699301470216) (lf 1450033) (lf 1450033)) (node (lf 15369789603) (lf 101166479114282) (lf 15369789603) (lf 15369789603)) (lf 102263037575179)) (node (node (lf 6641530511650192507012) (lf 105561572507702) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34088820228122) (lf 134704134553680) (lf 34088820228122) (lf 34088820228122)) (lf 1974385) (lf 7084360455804573614104)) (node (node (lf 4228112407) (lf 1035930177333149754) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 693631314737446924) (lf 954875284410613892) (lf 954875284410613892)) (lf 3260675) (lf 981868290106933272))) (node (node (node (lf 11074117765) (lf 837764092583657516) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1080976069211586636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704925252) (lf 7231889373497756303386) (lf 5704925252) (lf 5704925252)) (lf 1035911484024225803)) (node (node (lf 3288473613) (lf 98964502806580) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1103478675124649996) (lf 16174686381) (lf 16174686381)) (node (lf 1099004218327990436) (lf 114361558089808) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1117004865827602443)) (node (node (lf 17593863929864) (lf 1008922871206674486) (lf 17593863929864) (lf 17593863929864)) (node (lf 69823216672815) (lf 828743704423596040) (lf 69823216672815) (lf 69823216672815)) (lf 1153054011731607728) (lf 981868287690719256)) (node (node (lf 2617548835) (lf 8855392024062220468288) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 101164465848332) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3244303) (lf 7822194192156302082076))) (node (node (node (lf 10268778629) (lf 9150449846254446313516) (lf 10268778629) (lf 10268778629)) (node (lf 26391299309580) (lf 1117009264277127252) (lf 26391299309580) (lf 26391299309580)) (node (lf 136354475966616) (lf 855777391849848864) (lf 136354475966616) (lf 136354475966616)) (lf 1116978477548142599)) (node (node (lf 1543675923) (lf 9150566944242804670516) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 134703328296982) (lf 12550824099) (lf 12550824099)) (lf 62129454243913) (lf 1117018059967332363)) (node (node (lf 120409073885339) (lf 1080989262411497526) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744825) (lf 936849886690279432) (lf 141300197744825) (lf 141300197744825)) (lf 2007221) (lf 864774696171208728)) (node (node (lf 55528894275619) (lf 1026926276613275712) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082885) (lf 882786895388737556) (lf 114912724082885) (lf 114912724082885)) (lf 3178785) (lf 954848888547098652))) (node (node (node (lf 112711552868493) (lf 8265123224305089069100) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1080987064327864416) (lf 7449485359) (lf 7449485359)) (node (lf 12913288357382577569822) (lf 855785095276511268) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 98964502642699)) (node (node (lf 46732801122309) (lf 102259413696566) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 1103496268921569316) (lf 34638307581975) (lf 34638307581975)) (lf 15168258218) (lf 8855139800492854706200)) (node (node (lf 17594132414476) (lf 1008908577555415098) (lf 17594132414476) (lf 17594132414476)) (node (lf 46734412128323) (lf 828743704692031500) (lf 46734412128323) (lf 46734412128323)) (lf 2097396) (lf 83571340017688)) (node (node (lf 15369281669) (lf 1117009263874179144) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 765696601867108374) (lf 14027448523) (lf 14027448523)) (lf 3211569) (lf 1026906483658915868))))))
set_option maxRecDepth 524288 in
private def p25310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ae16b831c9bd315642bf4d0584f613142918d05041d379e3128d3e9bcb0a7428e4de3803208222ecc12d0bb2053a6f0c24106320d1a6efccfd041137762d4805899df10246774ddb8abe156418b4dd98072018a6ebc19b01ce04b22ffc29d1b6508fe13c85ff047d375614e834c9ba734040964dd1833604b26e7c31906a60d1a6e6c3710741372e1b883a29b9301546e3c5a50b9218ba2dcc02d038201c42dc823e9b8b01a412a81c10bed370e1ba85569a87015469b8d429b470a741a74d9d80aa16942e4812c9b2f104c1eb4d8d893a007a6c0c5f11a0204c26a7c1391a8534e60ce8d3c8bef09e42fb47e980ca1fa2697c04f1a5d180e02786029a6b00dc0314d29832a34d2427c0c71b4517ce1fa85f28c6b09f469c463380ca3602318c1951a5118be0ca8d968c5b06546c6462b80ca3672314c2811a9d0166025805880ab012c02a40578096015a106c04f041901d60328074847f01a411f414f80ce053a0a9c06702a501c60328070877f01ac1df4213809e084a108c04f042104c60268130825b0134096412f809a04ba095c04d02550ef603583bc80e701940394627882a0f5a120c0690481054603381508bd318c42f4456d8c6615b224bc633092d1896319884e8b3318cc2cc46078c0e18b2311c6070c4d188630386208c33181c30c461f8c3e18aa30ec61f0c49182e314861c8bcb18a42f2459b8c6a166a2f3c6350c15167e31a85e68adb18bc2b644978c46125a008c59f0021166e2cd80108b3316640084d838186012c6c14d2d809e34b26a1c0e7009a350a25ec55b09790bee2af82fa8977156c25d44c18ab6130225fc55b097d11262ae844885f3157c17c42fd8abe0bf217bc55f05ed15ee2ac857a99ff157c67f45f78bee08fa6c1cd8300a93706253801e9b7f165c2bf4dbd84fa03241aa82aa9b7700d406780628c1f181c30745d58c661752694c0df026a04aa674c03b19d102a605485251a51083e027820e8b8317040544db988a6018a6dbc04f05fe180a6dac0d91ab7100405b47e99ab601d23ebc7d706761fa26d9c409016d36c615b80b69b5f034c0474dad81a60222301c603015134b61408d2c9b5703646d4460d8c6a18326d4c28b016d16ee02580a90b7618cc2d28059000a34ba162c2c5016d369e020808a9b4b0a3405b4da3876610626d0c4250a81367e01f80908ba30bfc2e84d9d804601d2214c429016d17162e280a89b3702a42dd86330b4a01626ccc0410111365e0258139025933ee2418cfa90c316a430a484f8b7602a2420c84f10c20cf44204d299a520aba6cac2c906d134be697820e9b1f012c6c74d938b5218026c8c0c300b7012c02d4d8f804e01526c6c139018609ec2e84d8b8096349a6a6c04b00520ed402b4d3986aa0aba2f9c4830839174602585d10c3e17cc106800d000a34e22e8c04b0b5a17446a646038c0608426c4c04b027204ba2eccd470bb117ee30f85fa9b0f02d421a4d85839209c26adcd5b015133ee054841d19f616ea6c1cd650371360602580bb00e2015c6bfc5a90b6908f6034823c9afb0cdc1ab45b98bf6187c2dc4d7b8ac234826b0c0d104d635822d1c5a30c3135e621c84408b87170c0544d77826a0ba2681c2d305d117de2fb8d03055535d616983209ae70cec1ab4d71834a0d426b7c4d90ae535b616b833d063935ae169831c9ad310e42a74d53880602da2fcc0cf1aa516f611f80a90b7a17e26b3c6330bed17be31885ee9acb178c2d4c6310b51358e09c81b88b3b01342ce45cd85a60b9a2dfc0b306a1167605485bf0b3a173409845ff8bf217fc15645b38c6a16ca6b0c03f0111353e034804f0386353c11f85ed1abf18d42fc46038c0617ba6aec04f1a9d356e2dd86330b61356606983e51aaf01040464d55817e096c1564d53806a02222d1c0a90b4617126a8c5bf0151353e0e1820e9a9b0154001812a9a9716cc2ffc6350bfd35261ff80b69a8b35140544d478c6217326a2c5cd0c0718c42df45a18b42180a2e4c6330b9134f60268d3c9a6b013401380c30272349e02a80a91a4e16922edc6290bb517ae69a85ea9a87066c0954d418c6617aa2ebc6350bad16f631a85bc9a7f177c0dd4d3d81ce34ee05485bf0b3a173409645cf8b9e18a42f84d398256015469bc5c91a6b18cc2d24d338bc2171e31a85c69a6316842f94d2f8be602a42d085c29a5b070c1064d2b855602a4694c5fd1a4f18cc2dd4d25815602b41a84d238ace16121a5c5610ae50d261a580b10691348627485709a3f105c2424d1d8a9a119a68dc07d07dd346614f83569a2f15642c5857a9a2b33f400f4d138872119a688c5690b0d343e0da83589a1b06c41ac4d0b81de155a684c07d031510de14a8250885b10b405784369a0f15a419d830299ef0ddc67b4a399a0e28e426b84e3147528e651e84d91471341e51b8a3509ba28ca682c2ad0bd6340e31985fc8c0b18cc3024d018c52173a67fc2d905ed33f60e581cd0aad186e319861a99f718cc3084cf98522147267bc405079533d62af81fd098133ce2ca857e99cf0dcc6734cf1880233be1b883ae99db100421a4ceb88020eba674c0d700c5339e1ef83ff079507ce10381f3003d33960e7825099c7134c66b4ce18aca15d266fc57519bb151c1734cdb854e14ba66cc2d7066a0c6a66bc1cf0526086266ac2a704b9334e20984171461) (q (ReplayFast.packedGroup 6 0x6547a7c0df02593d360d0812c825706840954f4b854e0d6a7a4c22709793d1e245842e9e8b067c2e84dc981be04ec06180251b91371e06f8dc69e8706540618dfa9e8305ec05e80729e7f112422f4f3d85fe18b26fdc1391bf6015279dc5a500a9188612d80748ba711f431085d29e730d8c2bf4f378c1a0efa2d1c5a3083517162e28f358c4211f2799c5050676348a798c0c504f63cbe3128d3b0b4a000c02a4f2d838634ba795c1e105d935761408d5c9e5300b43f44f278a8e0ba2792cdc71b1d3c8e24c84bc8ba30a142e84f218046349a78fc0251e3b037c6e44f1b878a13e278cc2ff050a1b9a78bc08707dd3c560df8f069e270514223845e9a7b066c69e4f11887210fa787c1e1096d3c3607d8444855b364c1564f0b8ace36062828582968f04d45a34bd19b0204e409d8bd09b032f6c09b8c02969336041094b43969204d45a14d1186763442784c0df1a752f4e09c813b17a53a0e1018e8305ed3c1e13d8d2e9e0b03bc07681889bbb10646ee86149e0710241d74f0187c63bfe1b983ca9dfb118c0a94efb809a06842e14ef986e6011400f4ef7833e04c22ecc19b01ce05d409a85d8986f30dc28648cd8736010c25f480b835a0d623e6c7cd119a1bec07d880a919b03dc07e878e8f9b1cac3e680f911993bd62a582ea9de715142204ef19a8a11b2777c38309ce12c2776c4b30a8615ca775c549087a12d2774c3130b1d3b9e0c58189007a0232772c3c507d93b8e24c84ba9dc3136c76fc49109613a1e25e84bb008e3a1a76ec3c107d53b6e16e810f05f53b6623a84649daf021c1384ed586760d62653c0410121327e0fa82fc8bd717ac02c4bbf993e2efc12b8ca69da7104c2944ed18922153a767c4170a513b3620a84848b1f163c2bd4ecb83c20baa764c38709613b1e1c3843e9d8b140c2c24ec38a2614ea0bbcbdb17ae05dc5bf4ec181fa0ba275fc5650ae53af61688ebb81ee0ba275cc2d105d13ac6079818c87f70fec2888c378c3e170a5eec43901f611025ecc4990aad2e9e5ec8eb117ba05e45d34bd997b230da75bc55f0afd3ad623a84669d670a7c2964bd997b205ec5cc4eb182ea05dc5c041d583aa075c2ab4eaf80d209e42e14ead81b210ca627cc7102ee313a755c06b07f21892754c28503463542753c30b1d4b045417e4ea381a2099c0464ea1834a0c9c0b442658516099474fc1c904a1285e27384e3142d284626e84e109b2284274ec3d1079e2e0a183c2a706ad0c061808547060d3a6e02181249d2f134c10c4c1584423052038cd7f00e13a3e14a80b69ce7037c0738b729ccf03bc0b8459b8b36169a69dc04d1a75393e160807f04e135162028e968dcf06546a2812e8dcb06941938e5c8dc70c9c21b46d780de0f72365c33304720caa361c44b073d1aee068808c8d53021c0c7466d892212ca32dc11305f104a60fa82f6824704a400981228c7f0194336865b00ce05fc0c08e730dca18fc36b81af0d5118fe336865b1ce61b9422b845d0d8603e431f466d8cda1b2c73986e51cce114436b46a988aa18fa336ce730dca15642bf858f0d523a6c371806500d219b4727469986fa1112336ce730dca15642bf858f0d521b9c03380690d32057c73986e50ab215fc2c686d70cda019c03280690d76092c5c94e3f852a0d3a336ce730dca15643368e8f0dc519b673986e50ab21b9c03380690afe163c33686a9031a057c34cce7f0d3119b673986e50b1a1b5c74e866d010e38fa74ece730dca163c73e86a88d77061435d4e9b9ce61b9474cc5591d1d1aee73986e50ab23a3c35d83c508e13a5e1bb83ae9d2b1564749c58d0afd3a460f08260874f152c25a439d873a005c1d34e8f8b1615fa746c3e108593a2e069808c9d1301041f18e8786e60e7a742c2d105cd3a0e2aa84be9d0311d42434e7f866e0c7a73ec06500d2393273dc395089139e62c982c90a751aee35d8e3d0dc539de2c8857e9ceb0b4419d83049ce739843734e71872a12fa737c24b066139b624d84f886cf16541b34e6b878a11b2734c49f003d399e3738e6580ce01ac234c47508d1398e033806b1c690c862a683209cc315842ba4e5f8b260b241b54e5d852a0d3272dc55b0afd39662c9857e9caf11042a285749cab06d42444e538a8612c2728c1190891363624f8d8c858b057c23742b5856a0b12727c66d1c9b0a9c12f4e4b81fa0602724c24b09f5391e0a281889c8b126c25e4e438aba15fa720c24b065538fe35d8e3d80d6019471dc41507b138e603380651c6f06c40bf4e35887211aa6b8c295064e35c2719c06b07f61892718c5c90b6138be0bd80709c5b00a406283b500b138ae25084f89c5300d40454e2786aa065c6c14e25833e0bfc095423f84aa070411f448b891615fa711c087031538862548dc09c3f133c2ab4e1d86f2155a2f5c5eb041d386e6e1839e9c330fd43124e1780460ecc1ea80571afe01ca69fc5c91a7d385624d84ba9bc30a040e18069009e170c2fd8de08a6f14dc2bf4e13892212d2708c0bb00460152707c0b5085d38361a280b69c17048409480ed05ed382628e84a109fd381e28a80b69c0b181c2fa4e039b860e8a700c27b098a148c2864dff893613fa6fec5cf042137ee6b281ba8b7309642dc4df987aa01ca6fbc12d1a0200426fac401085d37ce169831a9be30d7c2bf4def86e20e7a6f6c01d0741) (ReplayFast.packedGroup 6 0x44464b8833d1225443e19d83371219443619b831a947f287c2088a3ea21703b42ab510989363e7a883c4130a5d441603d818aa11f15cc1a5908e9f470b148828fa29187230c20888baa20b092c04381f904e53e8e125849b09fe13ec2038fa3079538361a18e0ca207055c197510180f60b0413850ff8ac215944b550fd82be11c287dc0ad01560d3a87cc88903c223d2871d0e311f143de11a8dd9045d43d626d8a8ea1e741142b84e5f8612397a878ce6110ed43be147834ea1db435c17b4427870e109a875c88b03c223e2874c1db0969439e19d8306884f0e144fa441f884e107c05b50e599c239844b150e389ca22f27b4c55709463da2870c38f0891437e0a58d1ca1bb139c2bb50db83c2436617682e701e6152c85bd0b70891435e0f581fb003d4356818892ea1a70c4472f50d18946155a867c4750f3943362b49070a19707ec17d50c99d0a251a4f9c387070a27ca863d03112954316041818ea18707847c250c1829606226f1c0431bc542fe0da8ed488cf151423350bd9d0a251285dc0fb1f1d42e607d82eca16f0df425a50b58222020c0c650b383c20b9a858c0fb1e5519b626d866ca15f0e1478850ad81f63ae2855c03d0249196e059842e86170c2c32d50a999c2254a853c4750296344a852c415082227f2851c041031942862088e549c7f0cc471f832ca13f0a9c295509d854a0a842e0509b836a0d6a84cc015003a0e7a84bc03b046142560ff84c0a12715942b18942a12315a42c2508f8ac623da846d085065541162b09044a11701b41ee5089882a105c4595087865a421616f82e1003d34ce0818d330375420e2ad82df093e155a840c4e90aed410682082e6a0ff03cc7d4507d83b63a144a5507b8a960b9a758c06d1d6140de153903687b3105403783d8a0f30a9c2965077893212fa83ac25b05d941ce23a8f0aa0e311d42c3506f872a12ea836c95113960cec538506b807a03440445069836a121a833c083072e0fba832c55d1cb115362a68ed8a0c715541955061893e07b425e4f279e4e15d282fc49f03e212f282ec06f1c6d076610a84a503b1416e1b99059808a0e8282bc1db20420d5a82ac44f0f59414e023905180861122827c29f1ae541362a9857ea0970e0c258489999c22262256c4ad0a9d0e9e1d382e6a0930e1421f5047808e0e8a822c5630aca259a821ce8512a14106167832a88870e1c221503f81f21cca81ec55b1cb140ee75c8960a0730b2c2a04e69898212f41cc8e689a330ccc68c503783620d6a7ecc1e11f490bae7ec82eaa06b06c40d687289c27078470950338a063f92818c1e11d0940be2c58538a05b15ec110853a84c301bc130502b80de0f6a814c03f0115409e1689016a04b06c476a501da03a0baa811c2bf04dd408614f826ea0130afc804501f870e3e6280ec54d0885406e13782710a8207dc80cc0d30115405e0ed82e6a02b08dc7148274a027052c237501182ce11ba807c06d04e93e367c684429caf03f472b500d88220f5a805c381088940260fc826e9f470dcc7d150078662401619581a502d5400e1a7832aa00302141384fff80ce01947254ffd87fe10d23d0c1b1035a1e827fdc4e309ce22ea400c4e309ce20027fcc1af09113e6e7cd87f69fef02cc1a74ff583b612da728c3971ca13fce0d2834c9fe303cc6814fef8036005c0924fed8296062a7f5c2d105d53fa6205852e9fcf0afc13a4fe58ad23f8e19d85849fc3055c0c54fdf829a35d27ebc0fd1a050dee1bd8fd69fbb13741a54fdb9cc223ea7ecc54d08813f5e1b984ba9af335e45344fd59e4e15ca7e9c33302960cb27e8c1b103053f3e24884d709613f3621c84429f97229419d888e9f9303f407d87029f8f007c17085569f8b03f407d86f49f8711d46884fc188723b627dfc0f91af13ef62c8848c9d6b10e475a4fbb858209d27dcc33713313ede15d82749f6b011c1f74fb381fa3ae27d8c0fd08813ebe1cc8205097d3eb641780fd14b53eae2828d229ecf0b0c7b34fa983b60bb27d3c5030a751b9e02686e69f4b03f41764fa383f212fa7d0c33706b13e7e0fc84bc9f3b0aec1b24f9b835e1d9a5f6cbeb17b6120c5f64f9981fa11127cbc41709113e560da86f09f270afc2a04f91857a09d27c7c4411f1b15341744f8b8696338444f4f89836212226eec0c71bb917de03485f69dc30e0c7704ea9809e3aa27c3c0d71a69188601686209dfb067477e4a1789b2285a6fcc0c11bf138be0158e2e9c2f030470b45f3819617ca31ac0c90c6918ce01186329ecb0fcc7b24d9981a236627a0c02b1e813e1626b866c9d2f0a6c74b4631809a18c2315c0bb0c553e0e16c832a99cb0a4c6724f8189060f627bfc06700d235d27bec297016d17460ca81390ba13dee69b80569b7b09546de4f798086049a7bbc3870dad3dd627284df09d22a127b9c0d104d60b327b8c8b713f603f43ff4f6f94ae0e1c51d4f6d89ae284627284e31431283e5098a11141d01c601180709ed706fc142820c9c53033c7144f69894a007a7b3c5930a7d3d961b783cf07793d8e198835080e302ec03880549ec300cc1d884af07153d7e25383c309f13d760e382189eb7092c1374d9984ce36627acc2d10a9d17a62da85e903c93d5e2ae855908bd367606f8025018636727a9c1951ea53d5622984349bf7065406180251bf53d4e0648d3a9ea3))) (q (q (ReplayFast.packedGroup 6 0x1cde88e87368fab3f2481f87d4a3c70afc8f0c1db1eb5477e19b833b120d05a6077816891ff0cec47f498d9292263419a89c2a343452c8d051dd9d0e0e728edc015003a0e8a8ecd0171e45460e15f853a8047008c27791830c4616ba136c1db04d9382670484fca3af318c09c8c22a3ab2ddc2578b82a3a7111c1d151d19a8a33ac1f551cf803a006c17151cd8a9242da8e5c1f522294726133828f0662069405b51c78936006c12582e11c9237fc198840702ce0f2a8e2c24b1eb609cc8e1c0d1011547060fa826ea37f13947694d7f880e3792315cd7f0c5546ee8dd88d2a36b0ecc8da46f38e361cf407e86f2a37b15f42a051bb870e23128dccda509a946de1f080d307fe10c28dacb312367011c8d151b187ca369a8d7c55b0ab2157c47780fd104d44ce0639132968f15445a351ad853a13ea8d5c82101fa29228d4cf4f15c9469e2818582a34b00ec6e551a38ab615746e551a18a2e14ea8cfc55b0ab215745288a5b09ca27fa8cec4dd0f55466e39881e10f59466640880fb0fa5465e0ed85cca32b1ecc07d88f4a32703440c740a9819a02a28c8c569067a16128c7c4a109f5463619a8cd906ae408611c9020a31701ec13a4eed83c23bb2123c247066137b600a8deca31307842e651879d0a1d028bdc0c5019203345aa42ab8556363a699c0df032a34ca89cc035227144ee19e82d706352796250913a8bd327942f4917aa30b144c71549e582f645ea4bccfab0f7508461428210923727944bc833d1235460e05d8058a30311d42338582a2f72e940ba8b968bd305e461a402d805a096c2f480be9b270754128416b88c205aa1bac37507410aae6c982aaa24b0a1431250f18046015a6e2c0ab016610c2439c06f0e2d21be009886e8bc301a40338b928baf175c2f040a984fe02a2438cb7d16ee37145bd486f80360e82436c01d00360b8c6e14125806e0492435c86b13ae1dbc0d787fc90d721ac41181ad0f4d21ae0da81b10e05218e1fe83f70909216606282ad00b10c4e1898835a1e221d2386c04704110c4e228886d106a0c54189870d108a216485f8876906b15ec89288350b1621cc43184e509be21bc4388ee306fa113422a886b1e1a1c32892d17b10ea449443791810b1621cc2728862a30345ec43a830f0af5449618781fd224945ee8bd887109c2218a8bdd17b10de139c431517f842e02da8bed11f003e042417c517b83fa3c8a8bcc4e31dd945de25084d4a2eb0aec7ad5173879211b28b8c1a3067e45aa8b7c03b00c545b62c982c91d8545ae06683f51a5545a6023913ea09b41341964d9b8096366a8b3c1a11e9d45960708193029d075e12881d709f1458e1f08daf011600fc7ad5161893613ea8afc4a11c914576066835aa2b70eec27c515981d2037c2204d65818606e46b2805696af04dc09a8b568b37166c02c51578b260b0c29d4f8384963e0a8a9ce490496418a7a8c1351ea1188604383ec817f02fc3104e2f817a38ba78cc04f1e310fee03583fa9a73019c69c5133876600a402b50758be216ac02a8005041d34f60338d3c9fcf41d41ad4fbb857e07d411b4f1385820acc05b4d5983f23c8a67ac0f908810ae603d8fba830f156c0c38cf503fa449425e85551cee3c4c17d41879ab2061c04381f91fcd061e70d8d59057241840c38395224e112484ac10d003d061e0c3845e8597351467583e6830f356424d906f030d0ae61cc9094830f35648ab9061093612ec25e839922663a241ef83c1057244fc0c380b70596454a15cc2b90a2e14f287ec3c521f9455e6ac849b09760e5422f8d59093612ec1cc839120c24506842801f020e056c0784d59a212356289cc0cf0119449e24e8393097535666ac9141093612ec25e8393073607b489c801f088e449a8a0cd59228145562eb85a6a29305140a18234a23b0cdc39a4e1b8ab639da6acc49b097612f40ff81ed1ab20e4c8954d59893612f40ff84bb1d0e447427f9149011a356475180cf0a82164c8ab849b1d0e12f40ff9149011a12ec27f8ea3019e447466b82351c8e156c70d51498ab6126c74384ff1cda0a5c28a84bd0afe452429891552279455e66b8317046945560c58157016e454e03080daa2a3035c11a4e1b8652386a72ece5d034a062a895d12b003d44f60c7818b01d63a6a89ac04502492f4689a89ea91af007c0ad9086840f232c78888d683e7081c0f94b478a2e13ea59fcbd1169e2d1c59f513b8a2613ea89cd133227644e40e4913ca29f339426a483f86760cdc41f431d866e0c728a6c15d08dd452e145829109f5452624d855b0afe14cc7438e6ca283450472251478516094232dc0ab0cb5451602384ba9bf331cc6658483199d00be0178df8a2870b6417c514189363a1c899513f86e6007a89ec0b504a144ee24d84fb09fe145489cc37b079544de16182749ceb15a473a513593460cd44b65133893639b427f81c9224544c66758f030a7944be0ac846ea25704340ad8188a23b144c736511b8a82447429d41f383e6447c895510fa21e446a896c28d09a944ae08582f891ff0cdc47f512986e2447a1a6c0ad01560d32893c15d0311449625e855505ed448e27f851704a14486085801ea23f0b6c16e801ea08b41142ba511d880610ba798c04f1e61446e4bd833d1239446608d82fc830f05540838186a22f021c1f5511582260bf2889c3350eb9) (ReplayFast.packedGroup 6 0x4cc031803b17060ec45c5409596e200145c383f516ea078c04a8b7909d606945c0828505fe17542618d45170a01ac37344eb88e62cf404a8b7909d609ec8f344eb96e600145c383f503c634f2239c033000a2e1c1db8b8a806700145c3803303cb0fd45c4403389d62cf488e84eb167a00145c38b751712120c0f180330b7602545bc8191015637640318b77007606fc5c18d2f050e2e3423981e48bdb005c03145d5812a2de40028b8703c616ec0c882851b6d16ee0028b8703c602545bc8067013a2dcc0d28b7104262e02275cb75000a2e1c0f1809516f213ac033800100122dcc0d28b71170204e47bd8e2489d72dd40028b8703c600cc04a8b79032216ec5c4828504f6120c0a9805b0b5617941ab81bc83c7032c5ba4033898600cc0f18b3c88e702545bc828109ea2dea0f2c005170e2e145fc836f1e6e10620f1cb75000a2e1c04a8b79016602ac1d78d45002e0dc45c283e900c601ac74e813316e23c645c081a516e611cc5c4846313dd00ce26181910166078c1d78d4506e22e145c1806b0065078e04a8b79050a082c5c081530baa353a019c0291b3500160198b7d000a479459e4033800a2cf45c5803303ca13ac2918b8d03c602545bc827b16fe02545bc80b3016208ac5bb81bf041e130c28e41e3826602545bc827b032202cc05581e316e1079605580331b8a02545bc827b1716001459e8ce900c637648ea84c1002e00845bb81bf1abe083c2f6859f03ca09545bd83ed09ea13dc5c684d50a462a0a019c005167a38140194d5f898633aa275c09516f2001459e8e0516ee06fc5ba80c904f6013c0c880b3015604cc5b884eb0c0218d45c081a516e62e240338d5103c60fe41078623970a130c6a244eb812a2de413d8d470bde083417f8b81034a3742019c51f053e001459e8095045e13ac5c591d5006513ae0a38ce8806702545bc8b77037e0a7c1178005167a2dd4064827b171602ac5c18033028e018c00b8ceb0986083c2f685f50bde167c311860103ce13ac15782e50ade0d4c18b4d379a0218ba002cb8b000a1b0e0618b748bff14d421a45d59a6e016a002c00502a7357c5ba4005a3ba2e14035809516f22e243618191157217fc5c681531a9a363c02a8b8316ee0084002837119e2130c26785571a5e3c1c842828116fa09945bd415380d602545bc804f032202cc05585a50b5616a42e485d51d561794754828104f62e045be81a51a9e14d45ba8b7116e610d473984630902054c66c81bc9ba32dcc7398dd0a3bb02545bc8d45098647745c18029076a01642d28d411aba2dec8fdc4a109ea13528eecd4507be196c22584a123b91b0e05980ab23f22e345c483f9170a1b0c1da8d4517060f7c28984308d87025c5c491fb0b4a0fe45c2837700b200840148b8307be1b0c32d51fb9a821724053809516f247ec261820f001a2dc43178b74a3fb13d45c251fb97120fe46a28b84812b2dd48fd8d5f01290aae0648b74812b2dfc11282ab012a17240c881a516e239cc09640958b4a02548fd421b84fe086a04ad1f5016203146c78b771eba134c5c6809516e1353e0d28b751a9e2dc28fcc3fd171102568fc8b75012a04e48fdcdfd167947e66fe8b3d055647de09c8b7485570aac5ba51f59e762df2155c2ab171502566fe8b8907fa06945b98b3d0186025469e42ab9e760aaa6a7cd4f16e50aae8fa8b8d16fa2cf45c0835504fa030c4bb8b77055609546718b7aa3eb2cf40618b811e762df429186350c0225dc2d48d8f16ed3cee1108b7e8437148c1574095967a0254144827f17022df40d28b7516e239cc09c821b1e4a2dda2ffc04b050e13146978625000a3cea20ec0b71d1e09dc14c828f16f62de45be81c30bfe083c2fa86071c01031e14383f1080210142888b89170e2e141db80c7133e11e420e51f3882a06f419c83569bfb08945bf412f9bfa04ba8f8c3b51f730ebc1b88b828bff13142ff8b8c87ef2e3429283f7019a130c13b8b71009a067c1098b7905262dec7dc8eae8427067c02682ff169235442ce85ef001a084a5a4c00900162d226e7c06903863c1a6afc13916e108f613c82550556373c11e4cfb87ea33ea2f8cb7f043a2dda0f1c5ed0be2357c2cf8d01025e04b417f800301ce39cc5bf8b81045606947478b77016e2dec14781e316f947be006820ea3db065c13e8624a3d701a41418d509b5709ec1408b7d1b562dea8f4c0c700b1479e5be91e5845a2dfa8e0c0cd0a4e1072796c0691e5945de5bd86e516e544760a38b7e986f0954314450d8a46131413d8c370016083c2fa86070a1930de13d804f186d3ee630f850c9c0b08ac5bf45eb8002002c2f5499f80d60fcc2dd499b9c0a083a4bbc21d16fd078e0e0825503c635ac11e491b80f6063a2f4c2bf238105de2f4817692333ee44ee490b9236267c19a89669213258c4ef83351335215642a8919067a25da42ac33b066e2422420c91b06760cdc485483f908220fc426833510a9444e39b91130edd358e7ae82368e6f1cdc3a54bd1a21e2f4241bc917067a25d23dfc0c31ac51ef64e087fb01fa22c2387c7d50f2d1bbe377870f0f7e03ec3de470f81ee03e441b46ef8e1e1bbc07e870497f344745fc83d3170d44761ea83cf17093cde79b8612824f0114093503f8336374a7e4c0412345203628991768f9f0cc40d2832a8dfb1bf440680fb0f9d)) (q (ReplayFast.packedGroup 6 0x16405c81e5167a01540548001033d054e0048b7102a616ec0cfc19f16fa2dc40f28f311679067e0048b7f06ba00840a9c06900ce45da010cb7100b22dd40ca80b903ca2cf40258f2e8013016405c81e5167a012c5b88b81033e00246a885ef1a8e00845bc82ff0c0e003477b402196e22e040cf81e5167a012c02c80b9001218942d2819b1706054c010802716ee071c04b81c386e2007a0a9cb711702067c0f28b3d0096016405c800902a6349a0cdc1e5167a00a40cd400997022dc4000800b00122ddc0cd85a51a82181c4bb8b788337016405c81e5167a054c02a400996ea079459e800916e2016405c81391e49031e87d8b8080b30164054c5bb16e1016611f8b87033601640638b7904f6079459e82ab01522e0c01483b31b3617ac035862281530dc40548b7b047e2e1c02c800503860ebc74780b717020a5c1fb41c383ca2cf402580590556031c5bc827b080a2e145c48eab0bfa08fc5c38409171a14941578353016a00140e1834f1701070e02c80c716f209ec15581e5167a012c2028b8517123aac2fe823f170e10245c685250c6a2dd2054c23f170e066c02c80c716f209ec0f28b3d0556012c002806903863cb47578d51098617ec30f85a9051e2e0c1b88f03075e2e3405a8525015209042878353066e37845c0428f80520ecc8f4423f833601640638b7904f6079459e82ab00960014200823f171602dc14b8b7b00d20a3c6a88f2d0b52130c7168cf117050a3e11f8401000a02dc14e828e847f2e2c11f8b8500d62e34200819b00b2031c5bc827b03ca2cf4155804b000a148c262841d17020a3c1fd8e330c060cec2fe821a851f2e040cf8b70847f351426180c700b22e3411f8b8103362de413d82ab04262dc211fc4010336001420e8b8a83372dc402c81e5167a00148fc8b8d17120fd41fc8b87170a35240cd8b74818f031c1498b7b05362e3402c82ab1716148c4bb823f16ed031e0638b87000a356a063c059053e00145c580b7075a0d1a02ccb7d1716182402c8005098a11cc5c640598a1a2e340f2800500b22de40638da9016e2dec2fa828f00d235745c085ef23f23aa45c4405980b200141d68da480b318242868b8d03ca00140638da916f617d46ae8d410b4a079459e91f103ca2cf402c80291f71031e14381e5167a001405a85111b6a10145c38b89170a14841db899f018e06740d181c316e62e045bd832704ca06fc5bb451183ca17d2286c00508e70a446d9429584fe35420f2d1e71c0a11cc5c681e5170e035c0028401016e2ddc3618b8b0a4609dc1558b75098a06fc1078d050bde09543008b7b0c6a0a545c0447383ca2e1c06b8005080202dc155829f16ea0a5c14e8b8106aa381443841e58d862dc45ba819517160aac0f28b7f0a1a08ac5c6847316ed0d466b88364868f2df429382ab0432071c0e78b77047e2dea160cd4509f1078e0cc8eaa80670364019419b85360a745bc8f3d170104be1468218812f2dc402682c1157204bc2ce84c3012e0d1c5bc84d3171a2e2c3058b7300ce066c0f185c30b42187c1a88b811e762df4291821b067614421a8cab90b3a0d1c5bc821709a2006c0098019000a3f1c1a841e38b3a0d1c5bc8217000a02e40f180b708022e1a1a3cb71068e16ee0d08b88868f006c0098b71025e0bfc5c082c10b3a130c04b85d5000a2dfc2dd8b7d06ba0d1c8428db5170e078c7968b7b0dca03c22ddcb710b762cf42ce84c3058203741558b750272374c83a45d5851e0a545be8b7b05563cb22ddc12f16e21b9c36180050b3a025c5b88b75032a16ec2ea8b8703c6130c55c8b7f045a08ac5be8b7717163c542868067171a2dcc2678d0a8b77130c1478217052a2df45bc8b7b0556373a04bc097167a04bc5b885bb0dcf2e0417f86c39bfa2de22ddc097167a0fc42ce80050b7602dc747829d231d16ee06b80a583ca2e1a04bcb7123ee025c052859d09862dc416080dd025a340483a8b7909a647e45c6459d80360ebc5b882c101ba004c05783f1080a10045c48b85170e068403581e31a7604cc03191f7167904be5b882c101ba04bc1f8840508022e245c28b87034201ac0f1859c825f2dc4160801b002600141d784c30d862e1c2dd8b3d0baa035c5ba8063032a085c099812f16f116ee3738b7d00360ebc5b880dd171206840988d0123ee0aac2618b7105822ae483a8b790b76134c0778b8d16e60ff469e46e78d862e1c00d83af000a03640198da9231d1b0e5c481e300360ebc2618b710582037455c81a107ea16740338b4916e62de4305c0ef0b75182679d8b788c0f0bfc106447f8b82182c23f45f58d862cf22ddc4d10aad0b0616085f50b762e322fac0191d2d16ee2dd82c08bab035c6ad45bb84fe47d2160cb8916f20a045bd8287171a13d45c2828517020b041938b7306322dd42758b87014e028c06e848308c63bf479a85dc85832de413d8b7d000a09dc2dd8285170202dc1408b7b003210dc16083468b772de41438409171913ae1438b8d000a100c6d5447d833233ea063c4c5050e083c2fa86190c0e031a04ac419079a025467b447384f62dd40648409032a013c23984c3075e35141b68371170a2e245c18eab1d3a18247b08b8a88e709ec0648195037e083c6988b8907ea3bec796806b23fa2dea04ac46108f900ce1488d52800b2e242398b3d006600145c380ab012a) (ReplayFast.packedGroup 6 0x34546f98e2d934213944c24e2591de37cc4cc4bb79c4a2edc2748f7117da28225dbc82511da293c07e8bb69c4b345440084e709c6395c4fe4de1842a085c111806100be1344269821f075a02dc7028de109f5381600f8fc702c2050c7024e198212381e88f82f89c0b154c0784dfd8afa0daa6eeca6b08ea29d20e9c3711bba335c1d78d4519de02d410c81d30a0137766fe803b043e0dc42278ddc9bfb088c01d8371043e018c6dd80af075e08541b883af09a2134c8d184fb1f8e378613a8ce49bbb3c8c1d14b9b80ca01ac5cd4c23870e0f7260dcc2306aa306a6e9c49b1aae233a6e8c211080e39226e7c42b0a7d28ce5c191551b352896254824909f527c666b84fa864b092c138416782ce03c20b4c1a5064a05a23f7c9f1144a0e1451942ad818a0ab471647d9815602cc21a47d78fae1f643f74c13809a013c6094dbd80c245fa6dbc16308dd36ce8a183489b5b0bfc37f80fd0e5d36ae5498a9509ae2a326d4c349210a38fa6cdc025018604ec02a4d8986ee0f9a6b1c13518d1357e06c84349abb092c8b04d558ace41c2136c06d04d9352e05f8d4b1aa9356e47f898696eb139c5ba47e981821fa2409c40707951f560a68d6c8e1f1f54387881301ee23521bac3750ae5355e28d8e2a9a0b1f9c07e89488faf1f643eb47fd83d207dc00f47d99a0a1ff419e87d8855f0abc3c580fd0e4d1fa61e883f30fd1354e41384e5105d353e3988e610e65350e6a1919901f203dc4694d438f2a1c0407e87309a7b0cdc2c3854706390a5614a87b69a6f155426a4d2f993618a46524d27866a37aa68acffb21c5341619b83350fcd30261c08411088a12240bd83dc97c72f8c5ab8c0899f7404c6b64be997d2318c09a8c22993b0a141418c8698fb1e8c3b581b10dfd31ee66b821905364582637c1751f4130a60fc84c0921320944768a4f1cae2a2242ac85512112fe619b8d6a976f0ba44764bb581de05ba5c6c1951b112e2e2ae855680b7031402d4b8981a6458a2ffc0d90bfd2e1e0a18d34815303640544b85861a472a05dc0bb21e12e0e0ba91648bc301942f04b8181a646c22e9c5d31e9d2dfe27c84ff08123df25becd6304692dee0218d1496f30694747436186c215fa5bbc46f19ed2dd62b885431ddd2dce242846508160eec1f34b71853e3fa25b2c34919652d2626f89f2967b0ca48009084957315a42ba4a838b26289e1648540942f03cc8604a0f89ca336a4f9c5050a5112fe0f684be93df157473b499f873a0e8c02083ea92ef475c5ad495398de30a409c8b649237019402580bb1e4117fe20185fe91a311b41e3912f016d233e27f84f911930a5c28e48758b2a3ada147c505051d181e22386068b7b01a42de4871808a474a407d1cf1c39202662e8c0f02722d623e8c29904311efe0d2834e8f231054297474d867a214a39bd07b09651bf624785431d8a13ea373c38508891b0e2298fee8c6313942718a208c4727cc4fe8383144d187e0ca81ba8a6714cc2bf4023876a12bc011460f81ee03ec3f946098b16460a303c0451fde0e8a301c01500320482300c019003a426473483a28bf7011470145f585ea3a6a2f8c6fd0be203e407e872c8be31e4407b88ce8bdf0cd419e89ac8bd7062c01e81888bbb010c01f818c8bab092c8e38fa3200d173e01e90188b7700f404545a18aca24ba2cec55f223e155a290c4ff04e6101c78040a5814a3dd428884e709c22a0a288cf75151212ac7ba90f48a1f007412882971ebd14360a18f86897f363425f44eb849609ca239c51322bd10762c982c30a810fee28b8e0687ef447c17d43bd872e11221bac5650ac2254a1a3c01b002e047a17fc2ff01f203ec3e842ff901e03dc46842af855e202407b88c8855f03e407d87c88557222c441841510e9031e0638bb7175209545da4295905e03dc47c4293984a2fac09b8b5e851f135c29442819cda0dd427c423f8a06458211ec2d1202e391210dc37d1fe9084612584fe83cb0f1427f41cf87ce36b41f6419f8266048c59f419b81920a520a9c73722260cec19e874c829f0bfc31885cf0421001e1fa80c107a2118c0a785dd0bb6183c2db83bd000e01ca063c0c7193a096463e40c784b6095c63d40a9852214d416640a781963862052ca0f142e3db450e4059808244fa010c51d080e13fa004c3c11c5500161f18d568007000c5bc8f3b000a2df2001cb7f00060a045bd8285170201642758b8704f62df45b881e5167a2dd409c80a7014602e41ae800916ee009c6c785ab0b5e179430c8b8b076e1b945c48b73090617cc6a191f31bb90026001827b044e2df2002c00304f22dec13f8b8d04f6338c5bc4003801207940108b8516ea2dc459e800516f2000c2d285c91a82351426191ef0c5d00861fc8b8880072dd40028b7916e2079459e8139014a016406d80b900aa066c0018b8319e2130c69b9074800b17c45b881e5167a04e40528b7d00b202e405680051b1e16942d68d670b4202a45bd8dbd00422e02054c5ad0b4202945be80590172338c5c68b8b0a46086c31a8353018d0296004805901b20292004cb7103ca2cf48fb8008812f0b6417d4021838208f2004c00901522de40108059012e01a40338b7b16e6073c750891b0dc502a65b881e5167a47dc5b880590172079459e804b02a60d4c05485a50b5617945ba81950f7e189403381808153)))) (q (q (ReplayFast.packedGroup 6 0xf0c5484297873a0e8c1b98f5f0036129c27f829704a204848a151fda2aa1df22ffc7d90bfe352471551f9a27e13fa8fbc02109f547d614b82509b8347cc6e08020a3e7388427d51f1808a0e8a8f2d1e518d147be00d801702413a0e70582fc9abf10046af4b5d9d0647bc1db83b116b947be5b183b3197547b62238f95871e3e52252c3950859128e2aa84a3094a47a684182f8a3cf104451e45bf816a16fa8f2c3b318c9477620983810dad462e022887100360482741ccc116be0ed465b42039d06080c7c8cf9105f9424e20b8ff8a06b0e147e2c43f0a9212c2637cbf918de340a49ac9350ae13e6e15a918b016d2dc646b8b71003d3e5684982f89b5b0d2c3ae4d8d835a1fda307cfc50c1e1d826bbc119021a36325b8c15b1e7a36a23c9cb711b790bfe6d682ff0f2528be6bb8e74903f105c51747f9a06a3e523fbc7f9036a207a3d0c7f70f423e6c4e74ea185b23a828aac56f0b41373e2c88dce82db06940b6503f893a45525cdc0671735148629084fa8b37012c2cd40e781ce40fa806c3812019180600a8600842703248f640a78332029a0cec2850425001e0ce8006a36b0edc8da41f383e646da3fbc7f70df606d440e4f959f2a1f2a7c8c0451c1501fe03f8f90a3af04748c150038f9e400a1d2c04507493a961c283830f01380e0fd8ea48bf7157c2fd90cb1c0547560fd804505f9474e84190d705f943b616c855f1c0617ec0fd8096a1270b6c84183bd223d33d61a585710a8a15943a5894919ea1f9a548c30d223e45f400c90ec8d772a2c26c8a9084d709ac35d4ea1861a3a848a14ea799c21f8a719c1fb1d4d257615d8e32921706946d148419082242a49ac5450aca158c84989351d8e25724b3c96309b2259a0b3c2e102cd472e8db81fb03d6381a8dbc2f705fa045c88f4e079d1e381a762c3331d8946c62f481f5057e335c13a8231045e0c346dd5099872a4262889d11304dd1fbe1c087eea333140c73c506f893241ba8c1c55d1ed145fe09180029b4316446d04a35870228d28bbd0ad116d4596670895ea2c702bc1665155872212ea897c03f0086063a84cce7b0982043484c5121a0c207fc00f5099a24e156c84c511d8a2a3bfa6eac1a51ba9444e81482709cd313041c88e688e2b1bec3c2806f0e2943d615f8f5a83ab075413750f1857e092c76b50e389c22a1a0ebc1d709f943062898538a107047484150a581ee06b45ed50a39d1e063a84ccb7b0891425e0239096a107043c00f507b821a112283bc2a71af9418e16c90198abe401e250855693f303ac09049ed93f227b2719c3111c6534ce09a8d329ff712845c5431b9c320c6c2c98e431ff5400681888669ff73c644ff831b130a386472f88bd1a063c6418d8e191cbe22f407d90d30ef93fd619e90cc9c333c647fa8a0b144226ac4c2892d067a15a48388a051c3211ba7facf19125a3fd445e8ffb10063af43be898505ae11644018ec113fd3fee78c8ff51356261449688bd05ae0ba407990c11a4d3fd65c2831a9fd30f2427c4f1999c239844974b858abe39da18dc31b0b4224b45108985170a33ec5024b85930a0cf42b4844b157341c45054a1f942a2ae449349838b2a0da2318c309193d0c6e18d85a1144224b467d89848b4316846708630895b0c245c28c9f03ea0aec08b82370572018a18dc4ad0aee28844ff892d130a28142b482d7067a10e42a7848f0b0a0c6c2818f2e8c633c6449344ad8c62260c73089ff142624b450282d70ad210e42564631942a18c450f45a18ae60d2c2d048ff8a32146c05b45ef91fe243c47f85ef12dd356e28c84051c5523fe6ad833511fe24ba7efc5cd13093ee67f381829f0f40c445e40f181e20ef400f4f7d85620af405b4f1382ae3c4a7bdc01504a12dc65b88f1690db21b41d04f6184663d841174f75846608bc01d8f6181aa018a4c1c98313093cf60d281889b630b1c6d8408f81a2023a611c40b18453cee1c387709e6f3ae407986a89e6b38847244b739e220df45b94f31829608e46ba4f2f847213ea796c1e10e6d3c96742892a930726042718982942f285c6b54f21810e09ca729ce530ae53c6649584e3125927e685289f89e0f0e1c7e74f0181a610c277ec24b20c60842466c39b119a112277dc091194e00fc2604ef7a2963bbe06882cc884f27fc2138a129d5f45cc00f4eab9c42155a754c1b10ee93a8608490ec9d3b387486b423f847208fa193c29f06220d920b6c32702d93a3e08b91209ce7164c2a04e338b2a0daa5b0cb4f16c2120c5af4e25827204d454c4e198296349a1e5c461079538166bb83049bc307f47224dbd810e09d2256c4ad087d36de08d84489a2b093c1984c53808a428a5fbc5570652364a305ca0b09ca29f2214c4f909fe0a5c6c94421884210a224fc55b21063f1a0e3c49f038e12f210fc21f09a60eb4111821500be13446de801f0a7639e42be8fc70c160d240d34bb78afa14e21dcc3e71c51087e2698e2b09a2017c10a84d304460eb46f08061042e02dc702801f1b6e13ec67283cb010e08e48db82251c32115410f81d320ee050c6dc844f07720694305836516462bec58d8b19095e21521dcc0f1034e0b3c1998bb70aee38941dc8bf7117a234c45188df070a053462943b9904220444178803082e0e141dc4bf797ee262c7ef8a4297ef03f46f98bf7070a26125dbcbb71c4a) (q (ReplayFast.packedGroup 6 0x43ec6dd809108a20a5c16c914313f238fa14bc4d1052e0fba268ce19073a1c4c6588cb3076232ba101c715240504a640182f9101626aa090c20305b2450c67f81fb0252024401c855f0e1204840758e3f200e39dc058850116f90be62d089ab125a0cec51042038e120be4048845104063eec01c8e1906921c4c4bb84d10ee21eb2268c4d109ce480a268c771206a1e5217cc09108a2134417c82dd05fa07ac0fd801f00720be417e8349167e054c8b98bb50e0e367c5d3870289a31344228809089a31c2426881fd1f221302268c70923161e0c048855f09160fbc1f3906b09a235123c1c7090122157c73b80391c3203cc1a4871312ee1dc43ca900b0f111dc62bb871589d2139c3d5471390aa43745e84709889602422ffcea90ebd0fa605a91628123024409481f5193e0b643898fbb0e12382c7c88203002e00f41398275048a0af401c87150bfe33ac6a283e88bff17fc1f747158f0e10b41a485ef12ee1dc43b992070eee0e1c6624713839e36ec135c0d504e9024638981fb01221c1c17c826b0072157c09080eb0036401c3c182508e0f0b6488f850f0e0d02465078d170e2607ec135855f0122447c80387148f0738fc05983ae8e2b00e438a81cf015e0eba3c0c84109b6215238ac3af016a02bc1668b7c84a30ebc7818d45016a075a048c1fb03fa07ac00d84a70242450c0488715039e02b41d582508e2b10b459f89ed240e1c2c3bb87711eee1bda048c03903f6006c0908db32286129c04881fd03d60a5c1d588750e29094612891f68e2b10b459f81530f0633145e387810e2928d64f284a10a26453a507c45f04d71c4c0fd81eb23d209ac37fc2d90abe387237dd1e5169d09ae135871303d607ec8f484a706ee163e89184f884d700e438981eb03fa07ec13582d923d2006c2c74501816202ac166426ba3d2006c51a82f921c202448b9826b167e073c05680af04a21402135c153069205bc1358ba70dea1bdc37f86fb0f06283a51ad1e9094e157c179855690eb073c05680af04a2147427d47138e2621d468b845e90eb1c4c17e8e0b006e00e467f82f705b6155443a80ad04a228d25b1ce9709f528d627d8e97046521d651a8b63016a21d25b1c0b7229608da51ac0b110eb0b3411b471385ee0bf467f82db210645cc2aa855f08520f0c2af82f70aaa33fc67b84288a0315541bb83ab0a3a1402384c0390abe11346df47078aaa18c488f46bb88723b4226ec6bb09ba138c5434631878613fa251c4a314f916fe25385008b1f157c74e44a3949228c453a8f0714f510de6bc8a4e86172d8c6368139184d0c262518a8c84d71c1c38487130e223fd438c403990ea00e20e7cdd900c600dc17e40398612397c01c81cf03ea0aec3188275028636ea01cc1cf04d608a401c81eb0616450c17c8555223e0eac1b284370b7e379427d44ada2aa287450c8fab14410c2e0e781430abe073c135803903d60bcc2ab858f094e47a422f426b85ee073c17e8037223e0b6c135822f06ca0eac3e8426b839e0bf401b80d50403050c03141cf90ea073c13541efa36e07bc1008e06839f12b40e7426b839e0c2413582f902360c2a135c1cf061209ac089814884d70c246da82db05b2155413581cf061236dc88c9205046a339474f829b0a0109ae719826b146a073c184830b861636d251ace3304d63cfa4f6c9ed05261dca511ca35149d1e063118a2307060e1420b82930f013cfe17983090b1e4862135c1cf0612046c6db91d51f2a09ac0c74e338612073c88c91151b6b163c22f4a2387060e1451141cf90ea073a6b0c88709ca222a0e7c3090b1e073a5aec3c31bfd073e72f81ce8947209c53589990faa25820e7c4a31ed22d746b08d45242a07f40fa81fb1b96073a6b0c3090756358417e82f905ba435a6b0cb5d061213462af823705e6155c268823496bb3da41848d5f16ba0bf417c8d6105ba484c1f4837721ad2d767b484a31c66351415b82bb20d62d740fe81fb1b960fa43ec8db49c67128c1848e3305ee07ac0fd921e9c670eac251911f1c66117a251cf69089e0c242af91ed1e7e043c2518b5d16f60bcc70e4b5d86120bdc16d8b5d056e474a251c3ab09453da6184858f06123da415b91832402485c0f581fb2436487e2af845f0aae48761bc917ca4370c2417992198292117a900c3090abe48640f581fb23d20de490082d90aad4806184921903d607ec8f483711cbe07f42169200a433460c7b482b7242f0c248e9c2f704660b6c10c518386120eac251918303d607ec8be845ea3070c2417e82f7223e045422f44a389462e2c16e82db23a53da67b4830916fa08d414c83649ed3460c1848f6905fa0be40fd83ab223d3da62af921500860bcc7b4810908bd48561848236a3070c248c182fd03d618c417c82dd0aaa450c17e855f089245a42145183a3060c241798236a307043c08e830905ee460c0f58b5ca42747548944c2d93ca3512003c0e1000d2f8e5f18bd5827604e45ea4b4b985a2d2a908cd451e0639b2907ceff119d1c0e3808e610e0548366a283e6a417006c1d14f9582363e52904ca1d13ea10545054b5796ae2d2a903c77b0ee210543ba4c2d985e0ecc6164e9f9d3e13fa902d1d506e647a25aec2350fa20d923c3c42d16b91e0e3c387a308261e0a901c7b709ca1eb28f4d11f23d11e1e20884170f0d48065ae831aa3ff) (ReplayFast.packedGroup 6 0x1740248437061a04a401b8063015e0ebc22591ee825301740248437061a04a422591ef0c060ebc05a82188253017417a8049061a08c4094906b007a099c15891c323ee129c254908323160b2a094c05d061e012417a823105e210dc186803902520b6c27582530abe122c2258e19069202948f787131e060ebc6418c730a22205c64d8bc91996333c1f88c13019606641438f288253157c09442db888e462a094c129015e38741d741299a8a1bfc16680b5051616fc1d7404980ba0c3402481291b762f1c0c7412980ba0124112822b045a0c3421b830f007236ec13a84a10abe2f1c04b82fb05b60b7469b851b1b2604a401d91f8825336ec2618e190692112c17e898d025239ac5158629193104a670c8709061101261d4812917aa10dc02486a907ef112c1ce43a9886e112c024839d17aa04a425090ed0a1e0ea486583a287530b6c2aa8571078a25da024c129009207d45ea83ab031e02041fb4049825201745ea9063009101de20083a88093128401c855f0aae0b6c17783ab0b3a012403b84d104621bfc69b44d1894233945b143a985f60ea438386e6875301240418f00825310dc22581288613354c3ea8308825304a421b855f091504a62508bd500720174187830d09a204a483182fd0692406416d82ef0752168489480170082267c1398275044247ea2d0c5fb168a2f0c5a083b507622d0a1d4c12905fa0d242d0839d0ae20f147448bb506122dd42728ba70751168643a85fb0e2a16846b04715969604dc5b545fb84062d5c66345a18b422a2418389dc8b43139438a44d1886e112c01c805d061e0c342d08bd50ee20d2417e84d1073a10dc2408e6b0bf62ed43848bf518a2202c0ba8c728e13080c27484e70e11202e49a84e909ce20923b8d0ed09a32f5402e830f0b42157c831900705b60bbc01c834900ba0c3417e83ab0942288c14f822109aa0a445f182cd07ee01240428771101613425f1c0d100921672511c3ab09420c3418782311d2e167402484fb19ca02143b88203101713a42738a2317851dc6405877097ab157c02e84a105e2155a5e3c2f120312f0e5f88b67027631c25bac82f0f6e296c7df8a6e883f069c20f4b6d8f6e0c1c3b64b578f5a0e143ca4129825247f2048c0910e012d460a98b4597c62d5c5a2497792ee01040c7480b96d62f5463944378072017418784368fdf0174187830d08bd1c56417880b13cd09466a28251003a1c523b9c7731e761dda084c2f7021213843f74b4198e20ed45a84a91807633a481c806294a7452c166498d824234ba1d4d03510210bf63eb812f07520bf2314c98d0c523282515c2f71456288c2748cf494570e0c2738ebf14551f562738e2d09ca2a544b487d514dd29362508d571d3d28de1539106945715dc49c4a0f9ffa0fb21d4c0f902a50de66a2825106f20ea446749f9876a0edc66247038e061d243dd833b0ed927b616c855f0aad26366508c8104b22f0a4bcc7b30a0a1eea4bbc2dd031e1c1c0c4808d015605c249acb6b18e630ac6fd8bf48c47057c1e484708b1f188c511405d8b1e0b642af805d1c3a472a3f1c0b51fed163e02e858f23951e0642a812f10820e143c08ede8b1f0de402e87e30b1e13e243acbf316820ecc5f848179792332c1ea8cc68b1f01748e5805d0fc600741bc8e97102e163c0fa82bf045d205e02e83790fc610241d588ce8fc70ddc8e547ab888a3bac21f450f8a1e18c23c1c99713ae0cd44ad476f815a02bc28e4715894e163a37fc29105991b9e745818e895b286c51084d91429042627084e71499017602e81090dfe3a8217cc2f9095914465b68cc907663332084c05d08aa0174229810900ba1c542888e0323fe46148d842fd90aa1b9c09742f785ee0bf45284715821207d428882bf2029144601c84378b2e3ada0fecebf12c504be4c69111066e0cec481410980ba114c0844115846e04bc11941098212115402e4109822a04240fd81eb00ba144408481fb03d6017490e843700721c5408481fd1b3e0e7408a8a3517a238640fd81eb03b60d2402e858f1522006c1e4816f06120bdc3368bc3189e20aa288d1ff243a163a21bc115146a411208ac05d00721c5408481fd1c3210dc3b7839d021207f401c8bd10e2a07ec1a4805d022a0c2454882f70756144466344378212017421b876f83f607ac8ff921d0ae313fc8fa84f8886f1c5401c810903b607f421b8e190ae2128405289348ae3157c2ab810903fa367c38a803903f60d2402e82f3022a2ed43b78ba7102e20743f190cd105110de70c885509ce45e4214d0ff0ae10bf61c08385146d0bde1c183851451045623683c91521042617b855505b604242c78a351a89042602e82fd05ee0b6c2aa81150212157c21484368947334c904443780ba1c5417e80f30212045417b855505b610dc01c8bd1069238643c182fd05ee0b6c08a84a3075645f2251c42d0a2237e425144378abe1e0c21b8429898244fc21444378072386475784368f07157c8ff8428886f1dbc21b84e91a420d2c7798a528edf139c5ba9035069628aa38ac44f00b91c265348a4f1f7e2092268ce6109a11c0e3db89790f65137626e8daa89a3054c1ab876e852f06bc0d689d4839f135c3db4121994a32b412b8bc881231e940d8876c80bb04840e7805d0e123a0c0fa8121039e02ac01c805d0e123a0c0fe81eb01ae))) (q (q (ReplayFast.packedGroup 6 0x76c2604a0f893647da501c43916e527b620b8b48935f11d4242499f880a2dfa4cbc37122412636104870d20a125e650a8475140525de8a58dc0821f043c8eb4975877613fa4b5ca5701fa20aa4b3c87b01fa1f024b1ca0f0859257e253815b1c421ff404084ea92b71f0407b8716927705346b54935868e4382499c11918a61122498ce512255248643481e1117d247e520838714bd128e2518a7d23ce287248cca19070628ea48bc5031c5524468c982cc9203092441648ed870a0e0c4d7481f82ba207a46bc5172005231e1c78d88913f12a427d44ad9cc212b21d1c3a323e24312165c3a3059522660418fb49017021c354880b031522461248f2090ef056c19848758786007a422c15b23e520de31083c303dd20b68a68eae90533bd425941d7816a0f0440b81d6904b056c40fc1070311205e1e0840307cd1fbe3f78062901703ac89a45d38ba60c923f7c0d71a351f9e7af84fb049e007a3eec11121891f56897820886d70c441b547ab942e340a381c70311ad1e3e12591008f0b053475a477184961d2c3b8851a8f07078412e4773a062215a3b8c6310ee116fe2df85768ee30b843fe474b84963d6c2758631010a421484687e30c051cee16781db06f11c56125863122a63904197853316791c1e12590028e07093c84646ff849639046e88e4f1c19146e125915f0a36400a2b2c3bb047213fa030c0370aca1bfc0308e451d4e39844b182d11d76113c3d746ff9c8a018444c45659c8a0184753889919c2395c4a043799c8234647ad431388c233da047c2392219018672280610e06023c01b85651d7e1f7472b8fd5126203dc227873a811f0184722870306f1018637f806109ce00dc722856f124222cc818831321ea0c6a030c08f0dfe3afc03080370aca3bb449989110fba21140d890f512023e8449d46ff8b7e0de61a58e5307061dc2047c08f06f1159675f889086f31c1c22587150ae615941bc408f811e16fe2738f18811f00dc3a590f5011e0d2c2df88c6811f43d42c88037069643cc289808f0dfe3afc44f474b8b221d2c15f8ec321e51d2e51a90f28dcf0ccc83841fd89221dca030c0370dce39143a581fd1cc223c4414896305a23aec3d78061151613a450a41fd8e960d2c72281fc8f03422c7db46ff9d7e213437f87e68ee7078425947719d7e24ba3a5c57709c6136473087710e961b9c722806122da259c3da8ebd10591dc601b88fb22da23da3a5cce112d5018618882c90b26018488d4715806e3e2a389c7850f1e0e043bb47099d4a1dca373c03708961b9c72285770e121c543898a4f104a3ecc4af471591da1c4e27491548e1315dc37387079c8a1c0e27391548dff07840378ba880c3018416382368dcf39e42899044895b15bc25684e721c512fe00a84be8c63129c318462b806e377a23ec0cb08f918a605a8dd2855f05cc157460381a247222fdcf5b09d60ae404085d31c1a37442aa8e2102b639ba0b0c1bf02c211222f4c55d19e5174e1258efd065e454c2038f128b7f3bb443b45a1870e0e0c500459d9da6365c2b8c50322b5144624d84ff223a4582287cd770891134608c818e886f0eac00f4427849e44aa1d4c3331be50de61a58d051fa90c3e1258520861b18ac70841bfa38a0104275402d837e00b2184c1a10ba50bf611c83bb1bfd0bee53a882703622772047c08f1b5e14fa17cc0d9085d0bc6524838714610bbe1c287aa85bb139481a42db853e403a14bca9104610a06209881e84cf25e43db425185ee109a0fdc919151907d605284b283d72f4c5a141ab8eb60cd43a44161a38a00f4275411d87f613ea073c4910991025e282909e806f378401b405da31a1d2201bc05d170a00da02ec05d061e00e404b80e701e32f4442a857709ce3862073c03701e217a411c805d061e00e404b80e7023a26544ac8cd913a90476073803701e217a411c8039012e0474730899719b2256a08ec9d712ea44ec48b40e780ba0c3c04b8161006e03c42f4823900720c340d580e7134633644b640e7823a343c0738748835724744f5913b12f5058602e8039061a05847308ce11a1e1d2a0b0ce6102c1059e3c191df106d0586670891e81cf0b5c2b483590b0a0d5c0da81b70356218c13f86430c82170418280e71bd50476687875a81e303c404b8251006d045e14b8117036a2082078c037146a025e01b809700720b6428b900309e627b204bc0370abe39dc01b805d061a0b64187809705ea07ac0fd82270a7a047422f844919ce13e427e8281094e388412680f102c2108208ec1fb02ce435c7108fe8812f025c3f78edb023a47cc710824f09f20ddc84141178eda0a5c3fd410b9356288476a892c806f378401b40779daa2592024c4a1229e13ea01bc03700ba0c340248dbb031e157c178811702163aaa024c03700ba012401c855f04ce01dc16d81eb03ea07ec17783791b862dc203bc43704ce00e402e830f00920be4052830d0abe01dc0fa809709160d245a8812880ef00dc6db826700720174187804905f202942af807703d607ec1778e1d16e20d243c08ceb025101de17c80a5012e0d243c080770251099e01b810b022e0174178855f1d5500de02e8049061a00dc1338dbb045a08ac04b827506f10b6e17d8555050f351467784f884cf00dc02e830f00920c3401c80a5168a4114381412996d6331c1d98cca806f) (ReplayFast.packedGroup 6 0xbc230846302e605b461d44cf815e0dc400f83af099e442a02dc5a3019e2d64404805a93df168c4958c91017210641e88bab01a227f464440a79256324464983f50b4627bc5d580cf01a232244fe8b5918ba24ac64885a30172202402586150c2216a4053800100ad27be4958c9119260fd42d180b900ca303c02681a113dd27f68e08c9493df18942e2861108c210641e683d113f9168e4958c91015e2c1464a83b707622d6464680d5019e0dc46448bab18ba0ebc649852709060664607804d0b4609f413f82791916325c6438e1f064627ba2d1c92b19220fd403280b90b4617141e683d108c227f667b8c8e93df09f46928c8a93c705ec69f8f50933b32344b5c3b51929259627a8c86925703648a849199e822f9247acadb0afd222674c818690573cc40c641e983d220b23fbc27504de1ece04089008bd340fc8908e68884321bc22443438fee31f216dc1370619090e7d688f883eb06c41ad82db1fa101de01b88f500ee10844b5407783ea27f403b8395185107d603b89fd03ea0d0c4ce85e90e9501de1218a7b03ea278c210882b036201dc549424393fa090c2108343133a058412585e90f66126c056914b222517a60ed8a85006e436447a454d9f1a288c7d244218686267421081f513c615345478889054e17a4542803711ea43e43c1835704720ccc820442193de24642108a3b0a9a2a3c53d8343133a24ac108895f16a924ae1dd8626923317a448c8a848bd3153421081f50b2e396a2a6c92b12ca22242a68b631c8a2d74542454d92ca2224549842114f617a45368475030e2a140f08a0f0a0613f417383bb0a99283e0f08cdd0b0525961a1899d21ea076c742896493df24ac79b8964884324ac4f781f50842278a4f7c2e513de28ec5078a8514322a3c12190f905ce152c5b584b4943307d44f189ef141e2a141ab829f060e22241a1899d15262da41258f5b0dfa43a2507c1f513c60d0c4ce8e1b151e0c1c7d1888893df07d44f189ef151e0c1c4448357053e1aa483f8dbc93df10947de434386862a4a4bec5cd03b60d5c8108df28f1f3fc43544343925607d44f183370f560d0a2f4c1f51526278c23782c502962fe44ce424383ea278c121842195260cec4b24243884227bc15f82431f7910864ce8421170a1eac47a442193de295c415892b1fae26721a1c82b03ea31bc4f142438816109452b8a1914760e041ee806d064907d64fe85e9133a07d4161824312fa3d9c1a18a7b1b9e108c706434383ea17a44ce824306860d144fe897d1ece108451d8a190f1e20ac604906514ad25f61218965152615a4762495d858610748ab84031c1a034c192478f8bd2267412189fd03ea10748ab840308671e3c706424393fa07d4161859306d107d62f4899d13fa07d41218e410496454c77e8631065e101c67c8b3c848727f42f4899d03ea090c12591531dfa101c3b78cf92225090e54781f513fa2574159898314f617a44ce82431dae28ec20a832f02be29b405a80ad08660cac2aa803706ca2a4c23a8271030a483c2248bfb0622465452b495d83ea17a44ce89fd1c82092c2aa91f683eb17a44ce89fd068607d454287b38496283a0fac5e9133a0d0c4fe824b12fa47dc24784ab03e917a64b28b7114da00dc47a895d0f662a4c7fa8a7b0bd242b452b495d95262dc453689fd12ca3fd44ae8a7a96e32a4c67d896496d70e0c50c496b92d63ae44b24b6988963dba5b3c55b19e515c623a8fc10ae2160a5aed03112c927f6444803711ea25944fe803711ea08f44b24a1d8a063cbc89d49fda0622a124bec1db057609ba495c03711e921562df885485370a6c66b91f6917715ac2b3896c90a31f9407e89468b6f076c864423b9f9622fa0dcc5b707f201ac05e8e2f0b8206e40ee823b213a0972420c0b3085e39dc6e2483f888e44d23f5c8ad0e5a06d447247d796c612f23bdd0cf0f751b8e4c186e303151c6638c8a1d22aa391401b877b11750e661cc84c08ef7076c79246ff89363ebc1258e4904222d7484690851afe1bfc28d47198e3211543bd430f89363e8c12584c1061e07940df4719925600dc45d90ad089a27f22f7c1db1c8914f62ac8e5884cb0c1c365825c82cf162c29d41638ad20c0a090ccf708de1f1c132853d09e212ec2a0858b030e04847cf8ca682431fac3e382650a82162c0c38e730a7a0dec28984f1097a12ec74384f5008e4234227844703b60df41dd827102c608ac01b81210bde20fc42087d702a6059c5df8bed09c203dc88788fc82432fa4090871882c712f406d8163023904ae06f812a84cb39141bd826520224482132ce4504ca156c29991608e9b1d3442547eb8f8e3ef20b1c16322411f1e2ad849b1c2a39141ff8eff0e6322cc23747198f8e173442887eb205625f2090c71902422d9c39885cd0eb52d9e2708e610f6922ce2ab8cfd01de45a23e3c7c7116640ac4194125831e062c07581248fef1fdc0d78d8d13a52d8e74c8187225e2d5e0e4803704112d5673785550421023e2a5808f0df92d460af857f0aa60cc21cdc3930736127a4fcc49b1aba092c7d78631211a421414e8706909f078401b889c87e70fcc1e7884e825304a44fc8b6907622d9a5a5ca150b4227da5a4c01324152d0e0568e0e96832f845aa8137180d2a464d588030efa429445e4a2ba3361c5a38cc7171cc21c62511c37d142f)) (q (ReplayFast.packedGroup 6 0x178c6a38f4c814300c40178bab192632442418057191e0fe40cc80bb079e029c5ac80d106fa032c20c86170bca06ec0b983b8806304b46468c9300ae323c0228be500622eac1e98f410b6a351c05f40318142015c647812d191a0dbc0228be50062324c1fc819900d602ec05f8c0f0b96340402680df0c1a17040088f53018632240ca8b588143303c0508057191e04b4646836f008a2f940188c9307f2066403580bb01be3d446fb85cb0c1a049c5ac819317560654644827901d2321c117826916c617e20cac03500ae323c1148c790382321c75183cd077d03a602b8c8f00b609f413c827f1916321c64b80e90806120421a41279a0216ac093412d808a2f946078f511a0216ac0968d9b16b104b602b8c8f00b600ec674819517562e041f2844f1b7211541ce81870859044e31a82130bf900be0228be502f600ba02bcc9318ba066402b8bab008a2f940bd802f07fe02f405d805b017e303c2e589e30b661204089842e80af31746498199025a0f846488c5d1926120c1fa81cf01960f3402b8c8d0176016c58281bd06a606e42d286112266106c5ac851f006a36ec6dc84551b7d04b662e812d1922032c02b8c8d0176324c0cc8483039e06ec0b98e2916b244cc0dc85a4839f177c0dcc5c9017e324a0bcd0850661022600982e11cde0222017c02f192201145f28c5d181e05e4060802b037100be6488c8d0176385c0178b5883730f447a88e3100e500be060804517ca00ac05d8c93181e02fc06f85cb0b66171c0178073020632341e6843b007637ba0bcc057191d02fe0228be5017602fa04acd471ea1015e0228be50176324c04a8c3b16ee0f341ef83e319222eac0158056812b10146a2805b160a05e467b8461094222cc04a8c91085e3c8c1fb4095808a2f9405d83f5181e02541844179879a0f8c5d58c0f008a2f9405d81a11e9e172c2d98f4118b9015e0608c0f02f2015c0394195981e064e0ca804517ca037c026817b005601ac05d8f510b96351c68085b30b8e178c7a0810302020f341e9843b191a00ec1cf836d192606e4008416d9ea2303a096c3ff00b62c147a34127808a366c5f24113808a2f941e683e11e822eaa074c05b192601145f280bb080631745bc80c9033230ec0ba84630376175c5c140bfa2ce303a053d13310c20fca022c045017e114c22580a6817f011424080bb00b605cc0748bab030a317461d8193017e32340898c91019606ec2f185a92266133a089c0bf191a03a45d58c5d030a30ec0c9804502e6120405d850d16b2030c08940bf808a04b402d8127017e2d62093c0e9175631740c28c3b0326011424080bb02e6324406581bb0bc616a46c88c91076e3252074c04501d232340938c3b01d60dc443881f308a620fa096cb050915049e0368fec81d303a405e8c5c81d3011402d8c0f170e05cc24080bb16b23174074861e822706ec074c0e90bc5015e7188dd6808b317402d8b8716b20114646896b0176044c0938039025a115402b412d8bfe1bda093c11300ae04b422a81228227016c5c38b5900ae011464680bb02e6044c64881271c2e2eaa093c5a302e6016c01e818518763a6403381930e32080406580bb16b2012c01491331aca16942d583530bca06ec207862504ee0a8c6448f730465044e02b805b1d3233b2074c5a91a9a325202bc045191a04b405d8b0508be050c62e8b59181e030c01481270a3e0e2c02b83890b4a16bc2e486190c5e375c0e780e91876324408983d502e6061429b8bab191205b431943d58b7e27fc45e8fb11005044e08980390b7e26ac5058f8910050e2e096845f02862d64022899c85e70bcc7bc43898052030c05d805b00ae16942d385af0b92179c30c862f001e0e2c1e681cf1bea32420e7c5f31925049e0228c8d025a117c0a18b59005231740618c0f01e602ec0e780570b4a169c2e485e7171a18bc00780e9024e12ac220838c824f00dc09341cf808a323402d85a319da3242093d155020f3ae445e40bf828602fa022c045025a2c146e58107024e03b45ec83712421049e01b8126820f04b40228dcb160a073c08384b92215041e02d81071a6a08ca0e7c12d008a372c1b8801f132e18020e4c1c9233a1eb20e4c4d9039d04b60e48c91025a0f34226844f07a904b622781c91922111c64685a3087602ec02d87751a6a2d6401491330b4a169c2e485e70712003c3bf8c9308f204b460745a380b60ecc267cb8716b10f562238c8d01e602ec02d83d5175636ec2dd8b5902360ecc3908f270ef9072602d81c91be90c3612d830c83930f3462e843b0a1a111c5ac8c8d12d6030c01480bb00ae16942d385c90bce0e24007862f181d02ee05d8c5c82db094c12b825b190e2d8c63c40d18762325205dcc0f026a02ec5f240bf80763d8411490f6817704cc05d8b5900b634d205dc0511011029e01b812281470f34030405b80b624ac6488c93012b120c62e405b9926029c02d8c8f012a2eac06880a2812b324c053805b191e02545ac80d50147322413f827912ca325a04ac05b191e028c4958c9107ea168c05c80bb0b4a16bc30d8619012902ee02885a30175016e4958c9107ea168c4f786150c2616a430685b300b6322406880d517562d6405dc8090175016e4958c91160a09f413f82791916325c643805b17560f4405f8c79039205b46468047099e246462e416d9eca) (ReplayFast.packedGroup 6 0x78438590f50c12054c28190910e71122e245856f0956058c38c84d90e720c6c3bc8473006e1c2c81880ba82c7084c0b1877d093a0474271848a893b39140ed83d489170d2c3bf41639dd21d7c39c877f02c63ccc3bc41638ebe00dc05d87390efe08f408e90310e1635cc14f8163204e3d6a0b1c4c30ebe00dc05d87390efe0cec6b982d10e9e3a148868c3702c511ee23a858887ab3a1439c42a9867635cc1ac82a907a911060ed8f9a8833144c20c42f381da0bca207c019097d0fde7ed88f8801314640044303898e0c0a1f9c23919a9023e19b808e86d7076c0fa42d7a32e3912152c11d1c8a076c2ad849b05ce0b3c2ab42a381fa153208ec2a307ee27ec08e89a70072164c45b8927215a1ddc164836a823b249c22083f302e60b5c2408a15067615a408e886507ee27ec35886b31daa0d5c2c2819905420a941fe803722ee379a1f9c3f713f61ffc7d983f285af285419d82d713022824220840f1a1a1ffa220cd1114290fde22089a7124e11ec3ff8a1f1426115c1fb8a0888f7285422089a7124e0cec2b4855d05ae260423d858688834194151411d85460b5c4c0811d0882269a23dc2a31cee103c504444185863d6c192803f0882154c2aa9085042239241e18517083a034c4208d4888832574720411d85460b5c4c0835308e6092c22087070f9e02b405a811d094e0eba220c2a305ae260449382d9116e478c742441b9cee092c2a98b470e0d0fde8128a1485af0fcc49382d707ee269a16bca1505ae11543bb833d0ad20b4c7028fa087ef3ba416bc31906350a8e15189a722aa3ba450942a385ae28248aa8a13142a249c151803707ee1ffc688840f858a25e21fbc8b702e63ae42268f7085af45542288a128547260450a83370e32249c2b482d707ee28241ab83590b0a161c15482a3036a141c1828d391bd50fde228831a87e700dc45b43d585a23f946888e851a0e0ff40cc8f148773126c108916913f2471a103c20707e623a2103cee9040d0c768258383091e1672103c31d11ca225c47588ab040e0ee411c824b07a90ee6819918e863b0c741dc88e309b622d21dcd109040d0c76261831d211e23a218ec8eb11560ee418e88e6877322ac4758897040e40cc3044207877222ac10383f6863b3ccc44b4207863a126c10388e90b16103c20d8f491a2d106e70a854107be1f1a207c897081e22ac18e849b11d640cc27c440f840e14f4474431d863a239445a88e309b6124410388e909620e142268056863b081c474831d081e10662c5902d1019103e1dc88ab07ef23ac41d88e721ce225a18ec3b90a060c7445543b9840e3ba44744207877223942b182071ade238a103c2071c290ee61dc85bf11c50fce73088ea87733b8c103c37d1076126c1dc87cb040e230472281db073d081e1be83951cd6081a1dcc8eb0ade061c1dc88e687ab44ec1a843b98ac2348445a439f84c21594815431d91d63f9444b41c59a7a0c7473f847b038a16f21c5c1e1054e098c176817b1e9503a6074830e86db279c53e8f89105d0d461a8836d132a00dc66f88a086db11541b680570ea600dc45090ad120d0d460ed8e4506a10db6226899519c2241a1a8c99306da25fc4c9844d06a10e268b8852a86db16fc4ca435180ae0e1422a8753006e3c3445043099a8616fc3e642918c1e1f1213cd1e105cd09b646f881b1d7a25420dcc1b9109509a607b8820842700dc05d40bf9d0a02ee6a7844d04f21c8c399826d0e5e353c05d872104261c147748a370e3d02ee136872f017602fc39040bb9a9e09b439782790e461ccc1488ee908a21ca405d82691d990a46382872504f21c8c136872f0de2477439042799a9e1c8413c84510e5109e6136872f0e66347c23a8e6b0e4d09b674c8d4e84d311d41628726845f09b471b4213842602fe26f84e5017d084e20989f30e5a3564395838309421672102cce91bb21302100c4c10976127489041f3806e22f20f8d1450979073e428889c83831e244398700837b156c5ec41b9909e25820dbc44f1269065647f915e8327350c8bf416d85923682096c0f901ee224a092cdbb0249049e0db915d0911047e0fc830e81d3126c10881f1040a471c1e4801e81a30e5470a40cb807a03ac0c2811e81771c7c05d871c817f1cac6ac872c8177353c74c80bb0e461cbc39487211f2e032c05f872681771ca439280bb0e4102fe39487250ff210e43909049140602fc39540cb836a11bc0a58d270e3502fe05f872708ea1cca05fd14d0bd102ee1c0900d1e220eec2368726814f021c0c5831105760d4476b40a18c420f0c41b82f511223a3a04ac08710563c8202dc08104e1015e02b805b127e00dc46582d100ae292c19d845506b228bc3c640579492015c2df8a4680af015c884887880b73ba44dc4057806e232c49f9031047a291a022c563117500c60568291237100be62e8c93033200c464884830176032c0178bab0142323402d8057079a369c0b981bb0bc6351c022816d17c9015e04a80311922032c02b8c8f19260fe40cc806b008a2f9405d8f09181d02566078031005e2eac0508c8d1926324424180cb033202ec04a8c89014e351c2f181bb037a05cc6cc8c9d06ad029e0228f5117c902560228be5192600c464884830196015c64783f9014e106c04a8614814f01145f280df192600c464884830196066405d82a3037a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d400090a301020262124c07519ed07be19d868882bb00040ae824b1ba2257c2f0415d864a092c2f081571ef901d6162844d00e9026634f8f7f0cfd01d601b807500023b9422a880a80eb3a64000806700ca01a41b1809900ea2e4c72e8b9902ba38f41ff415d8dd60cdc34d409980ce01a404c86dc80eb0574226800108da0f2403a88d1048a11540f7407588da0f24000815d089a097c0f78249057a01d20f7c27303de063a12fc46d079215640c78111105a09245bd827283df3a6c17a81ee82b338d4363409b81361b72000ce990001020604d81588003021c033806904ee0c84040800101360264353408184be1b72000c08104ee0e3c04386b902e6024c000806700d239bc5aa854d1f46092c17082d900b21b5461f8689040e0e1c6198eb91a662ffa1c7c06700d22d541258e8d188230cc2418c428643019c03586d90dd611a436642778102021c190838f08421af416282768843021c0338069058a0d8c21087b3188110860338069082a1b0473f869287ff1b0419b869287a3148c62b438f9d1a11c21b1c06700d21a446ba80370ced0cfe71e86a086430b14171c6dd02b31a9c0338069013339fc1a8408182b202640ae80811c42240427f425f9c7a1b020f4c06700d239fa04cc25303d2026c04c41c580ce01a412f409b80ce01a404d86a50da639fc34b409b80ce01ac034846908d60c8434f40998126026404d809d00ce1a9c36e86c9038a0d420f4c1590102056c710821082b3056404081e9010e33da159c07b0102021c162815702b6092c7ad81950a9a38844bb415986ee37a42c58081010e0acc1378159105a33da0acc07b010e13445128159078e23fc67c42b38102156412484f71a16007a13bc06700d238f412fc6ab0dd639fc34d410b97222e8c2628ba081830304228810a81f303e405d410b821633cc060410b8aba1b1408586610182165403380651c963adc33e410b8182019c034825f04ee00dc33e8cf30aa2042c156cdd1086509de33880c116ce1b7c01b867d20621a3212fc0c113060aec33880c113060a7c032806904bd07567bf8130818307540608ee904d71b3c73286ec83ab03040e1c6db0d9206fe226811b9cc6015a060cee9023619841628037018219f208dc11b026300dc33e411b9ffe1b1436d806b00ca41943748e3b1cd61afa085cd750d3903067bf869c80eb1fdc897882c80c70f9c1f7808310e9010e2ae845e808338e4324400780c6001c010844b089e1592003c0070082010c08e85bf0215010e82d8c65089603041ff842f01ae2d3c1da8c6c808301045d2800718ce010c63483d100ea030663480c118ca0ec463640c186e24162021c041000e094c2258df5085a036487d80d70a3e318413a8c63169e09f40218dcd18ca0ab46364075823a16fc4fa400780820084225844f062e1594010844b04a615740038cf71a8a10847fd84a1089211bc9098ded116606fc1714007980631ac0d08bdb01be2e940328c6707f2001c6fa80b901b243ec06b8c6118c62cfc13e8d3a800f319c6018c6b03422f6c06f804d174a00ac0038c6901821fa41e8827700ea16d46a38f4f0262046c3df8be882370cfc19c89b4800f05dc5ed8c6918d62e9461a800718cd036e49689ab1a222882020c0211c5201042e78063089e111c22585650df604742df80da820f041c49640418082018e22783168083112c010844f1c5201042b28063063604748a185bf1521018e37d80d31be901064378ded0082070a010c26b021a00844998063048e129c1bb821080c7046c031834882370acc031c021088e24cc08d810d089a388425d831b03aa112c2238021220a41941c7855d089e24cc0318f3906c507562ae8b8b05c6072c0ea438f810e258c78b436388961e1a159c4470896113c010893300c611342ae83170afe165c0c3831b01e232bc5ad83b51965036e0a989ab1442282c85f892c80c7018c067818a804311342ce826b0236061408681190aba15fc710844b0b2e00841b1856104e209d419287fd071e0914115842d01b60eac468817101660ddc467402184d6043408c8e210aba15fc2ce81850b2e168c138827323e60acc0108cfd086d168e2ae857f0b3a165c6b88f9c8b3b0afc135811b030a04640868561003e09c42ae824b1c42473c2ab426b88920dc422486a904d644241d041eb83d62d022c4c31718da159604885bf0f4115866c282748a9b0074268c4a90492134229ec96114ea29ac5468ff51331091e00f9085048d0e3e43a801f089e0d1c1c7862089a313ec40984fe84d7020426841179b7609ac0314091822e024229bc20302a5146656a857e8a0f256c41e44e39c1a0cb226cc0ad1b0d133e0279124825b1bcc09687df01f61f0a263c4d709b61c6225fc03707ed12f601b8206839307243d88a110f5112e66028b53026e2f7a24ec58b1f25122e01b88a487ab056c3188e21211a242c27d419b83320ff40cd42dd87aa1d54245816305ba10643ac42dd82c611340a982dd0ea1122e3ab848b0eb23a640b1448b89160d443ae89ed02a5122e228816287ab00dc05d823d0e690c5e01b831682c71cd41ea8755006e058a1eac75b07aa36b43ad43d589ce054e39c803702a604740b1ce4503b602fa0a9c1530b7e1df20a9c1530ebe058c29e871882a700dc05d83d509161df41a9877f02c61c640ed80370176) (q (ReplayFast.packedGroup 6 0xc1c199832f0656052c2aa89751c69048603380370472092c38b82a704ba0c1c0ed8a2b066613041cc83910e05042e033810b21321eb2085c10b006e12ac51580750175042e033824b1e42076c01b90d90175019e01b80bb0e02042c3ca80670f6e048403b81310f5a0e2c7c2871703b6002c1bc4131821603443ca412182161e54090906f0f59048603387b7006e042c3ca870101760d4c1c587170016146a033c10b0f2a157401b80bb06a6019c38b80d121b61eb2033c7151cee0ccc033410b8e0200dc05d810b0f5a3f6438b811b9d821cec7d2410b806e0a8c05d406980d21eea060c03705ae02ea04dc0f3012901a601b80bb01821eb404d87b702161c041c5871700d2058c7358789203e1e5486c81db02c1042e03482c502c5030603481630136030437f806902c603a4060c09b0f6e1c5c1538357013f0cec3a4409b80d2058c1a98e6b0f12026c70d87a5013e1c5c060870100ce4174199814b024211c2060c15f0c46126c0f887d702f1027e0348163013639ac074409b80d2058c7358789006e02ec3d6809b0e2e0b14380901f0f2a02768f190d881371eb401b80bb0133078403ace850e9101ae51585cc80d300dc05d806918de1c02034c337006e1eac05d40678eda02441ac4065918a1f4c037883c80b3390c091808722790106075883e800301040008e610d1d01066708000806b04348428d15003d00561e0881709f1002e16782e901e643841de9084800300dc000806b0069000600084550015000602c8015000238e431e400180b200dc00080650082081a032c015035a019c03280f702f90056000864b000200dc32480150c8e3a140ed81e11c8a196201ac0010182019c032864f006a19da00ac06900b200540e1406b889a002a034c0150002019c03580690cc611a432a4069818201a471c86ae80d338e400a80c100ce01ac23486a4806b392c3514015806a005406086af1c721b7402cce95001500d600a80010cc50056735801501820164355833f0069016674c800a802b00d471c8035000201ac03280151cd6194c02c8e3b0cb901660008e6b0ca603a432c84730c7e3b8432840358016156406080351d261a9a01ac00b000200d473580e91d2a1ae436a865700ce01ac03283db03020df41c380f30892015a01ac00b000207a432683510b1a3adc33a806700ca392c22b8694802b0004060806700d2193473f864e8017030435680010cc2019c032817f1c7206b436d864308b21b14725813080030054162800100161b3a00ac0010d3a00040ea400b80160004033806b1c6a112c362400b800204c400086db00023dfc34e82c504d500060608451001601d400a8059037e000400a807500160164033806b006a162c7218e6502b1016636486870da60c5485f863a806b01940348e650ce63934375400b889a00dc03a8015006a0ccc005849b094218fc02c809903de1b7204cc06b01321a3c7e0868481330cec2b5867f0d8e1b8416886ba80b31a1c19d86d2806b01d402c84550069016603a80591a1e005202cc11b0d9100d6033806b0c7638d431c400b80ea115404c8059013600dc03a8001001601940348035175e2ee427a8bc100ca2ef42c0867f0da62f743634035830a2cfc01a913907861c0a02cc03700ea0004005806700ca0cb417082df01362e5c8558bd700b23a646008e8d026e018c89c8b4c8137019c31d863d0c723ad432240998002002c033806b189613fc126855917ed020607d805680eb002c00090fd002a3a6403a86dd0cd61b64873868880eb3a6403a86671c7a19ba03ace9900d601940348e4d0dd61a2c35e833b0ad2161c7c08ed4802b002c35380150d4a43f43508e991c7a1aaa00ac6a700ce01ac23486ae8017002c000806b00ca01a41a48363002a199434f86810676328c5e28e990d360a9c655828b1ddd005600a806700d20c7a00ac08100e9002e03a8081001602640c2801500ea019c034834918be2f9c22a8c19026a18dc73f82dc8133005403a806500d202041a48bb08103020419d833d0d21020634183370d0101d634f806700d2026418f4015800213d467284f709aa3512005c07509ea01d4000806700ca13dc0058b9f18b6005462a902f1dee311c29281c4802b13dc74680930b1646847bd400b80ea0004672806700ca020400591470516036400a82cd083218fc085809387c23a2a005c00b02ce3a32005c00b013e0274033806517222e8c5d08b951c0213144cd408180ea13dc000806700ca02045ce8c59205e071477b83d11889020603a84f70002024c17180810a720712049c58b05c60714040c415010239f435786a108ea3c6c35240818cce19cc78d84750cd101d66f4806700d215e461e4001849200040408b9b00ca01ac0348bb302ba01d45e2834d16f101d6035808100ca00040498bcd00ea05745e585810135024e124815d000202045cd806b00ca37545e2806b00ca2e3c0348bb301263a6446440938126027c0358065098606742698bac849301d40ae800101022e6c059817104924424310844d16910926032806b00d22ecc05a8b9b0166399c2ac8ff3178a09242798556849301ac0328bcb179a160422a86dd0d5e1b0435b90a10c89020603a8081078233da040c075000202042f08cf71e423b5c7be815507861ff204cc6af0d3e0cd4347408189ea09247af8a2502ba) (ReplayFast.packedGroup 6 0x4dc22a8760825f05344df89a509ca015c01b88a71e5a216c20b814912e204bc1a48d03199603cc354842c8293092c7ad874b058a1484756814882cf1cdc453415d922600dc11e88a6829b05744e0814d137a270c2b3857482bb05344de89c30ace05740b391a70c11059e01b891302ce076c453885b03c239144dd415d829a270c0ae805708ea3bc44db41679d0a229a0aec16302ba27020b1c5591ced057670d89bb134a139c0acc34b1385053601b89e5230a128420c89c1029a093c2df89bb0ab60dec0f88fc6829b25c445389c10b7e26ec8cb8f22829323b4668413d88a2015a09bc05721261fca098cecf00ad04ae01b85b711a5000600082a882270004089412780021712090c00108f9042e000916a820b000478a410380023d4a008c001002104060008d5081c700042e140df800234a206ec0011a55034659f814900b9030684488c2813f086466b81d11ec50266282918f00ed024e5218fb312a101c65038093215201c2049c093215229c2049c79f000200dc47086d11dd211444e68a65036a113452280fb027a426c68781271caa41a40d0827d081a11fa038c45514e10146028825904b62c2a028caf704ae2be2015c57d06d2376a011c5f505ea378a007c03f0125003609d800d0002008c04f819902f602f46cd85ab0bca06ec24184810b4e16cc7a083cd00e200ac6c185a512360a841ab8dc9099e037404c8ca908020be2006cd9b0b4e16cc0cc817b017a16ac2f281bb1e8201c40158d83001a008c04f848309020f342e385a50b92012c1f883f91ea2403408280c118420be4618400d8002027c0cc817b017a366c2d585e50376120c2d385b31e8216b430e859f0b8e16946a080710056360c2d4805102020414007800d01be03940718ec720f2079c06883570542362c23b8103060a0c042b5820e82073504106810281a306646c1848320f235046b3804b1c4e09748f5847701a20cd469681038206042c2ba84ef0999042e2a1856309de132a081c4ed092e15dc2b6854e81a30a0c1204051833205ec05e8d9b0b5617940dd848300a2008c04f85a70b663d042e385e70b4a1814038802b1b0616a402580c106ae372408180d104b20a0c8f585cd1d0a11dc1a040d18f0609740ee80d08207120c1eb81e3050a037660a8c2081a3034400780f50719034600080d10205030600080bd02f600ac12d82a101820b9c0f180f505aa0f5c068c37f0b31008e000819902f602f46cd85ab0bca06ec24185a70b663d041e685c70b4a01c40158d830096008c12d82a11b16078c23b80c1201a0f5c1bf80d10202166c16a82e681a310ec06e837d04022d2a060c103020a038c1734023833205ec05e8d9b0b5617940dd848300e200ac6c1835304a60d5c1998dc9004602640548c1a804700ac0bd81991b060d5c060817b00e2094c0cc802b1b060d4c0548dc9013e02f46cd85ab0bca06ec24185a70b663d042d2822120f2089c6a0804b017a30bc6088c0b050a3dac0f18ce100460f5a060c19902f602f46cd85ab0bca06ec24184810b4e16cc7a083cd0b4a17240158d830b52030406883f91ea2307c60e8c2d085903462e4804b123647ac19c812b182d03066cd80bd0b4a012c06082851e8a078c27a8c1c8183366c2d285c91ea2338c606409f800206640bd8d9b0056360c2d4804b07fa066c48d828906ad014607980510292054a04ccd9b0b4a17247a88c2480eb33ac06b85ec80d740ec4774069868a055c826405d80ba02643d6405d80ba1eea033c24b09420654156910280bb1d2400080670f6e12ac02e80370176190403484a100ee07241338f0b1f5627cc0fe838880d301a416e8a1d232101a601b84ab00ba1db403481db22ea28aa033c037017601ac38b806700e901ae02e876d0586027c2c98037017617340b1895d06d1019e03387a500d61e240a98411093601ac3c48f9f0976061c1be81c107b9027e0ed8e4503b601743b68593006e1eb4515913700da027c7218794813f01743b6806b0f12308c20e406b80ce1e9402e876d0b2600dc03581db013228ac1618e6b1eb636f4721879d0f760b7438087850f2902662f7806b8e9201a601b80be80cf01743b6816d1c361eb402e876d0f1245b403b8ee102a50176034803701760d4c033805d02c601ac3db8099013e39140ed82e7059e175438b8b6d0d96335204fc09f00ed026603587b70002130c01b80bb0f760aa43a4406b80d2019c0358cf7230901d604c87ac80d701dc02e8163006e02ec03590f503b601d2035c06900ce01ac04fc7890f5a3b843be406b8e2e1e2424d8e450976076c1be8511073e2d8c380405d806e02ec06085cd1456076c02e406780ce0b7403581ab00d21e74380814d006e35ac05d406b80ce01ac0d582dd006e02ec1a9878f16da1c5a035c06705ba00dc05d806b030e1c040688fd70f2901ae3dd806705ba01a43ce803701760cdc035893b0e0101ae03382dd006e02ec3c7806a80cf01a43ce803700ce042c3db8889013e092c5b18a2b0f760d4c3a483170ad20cec57d90711cee1e9204fc06702161edc4f2807700d2048409b84fb0262027c3dd41378f3a15542a88e51066239dc3ca814b0f4a1dec68941318a06348c3dd412180ce042c3db863106a64214198815b1c42235c3f3410b80ce01a43ce803702161e5409081310e2e021c89e8f208263))) (q (q (ReplayFast.packedGroup 6 0x2a7c5598a9902eb120c0ba8821100220720b7c3b715e22b646ce8ae082c704cc2be8af515d62b946eb8b231a0208b40a285ab156a366c47a4153a3e22c6a094c2b1069d03c60a9804f0ab6154c2ac822d1bb60eac1d680111efa114c3ec8e41034e058c078812882c7156c2ae839d16920e8c735816e82a7013c58c855b0aa6054c720885482a7156458c85530a362f42097c55b0ab215742af8309159500c605a80308243048c28c40a99d7206e2027c04f0152102467c40a98aa213e4202804f0aa23514467404f825e08b4054804e823b0c2428c40a99646156c256404f823a04bc11682290592156403b82bf0a3e156c2ac8afb005e2c8c02784c5164a02a458f81b904162c845768fbd0242120c26d8a74826f2c0c1138b22825f0b2409785350aa20b02097c559026e01dc0228bb70a06054c00884db025d054e2ad855913ba25847f18a8c826f2edc2ad8011095a04be55a8b3519de0ecc598411d844608840088aa916460ed41db8b1b19e22c7a083ca9b1c4a2a7a04bc245229609c2008c09708a20042073c33708ea119423d83bb122d033619b897c812f0044774801108aa025c06687f1121e054c75e848a819b025c0668037114a039c0978107023a3b8c791849903b617341cd896e820f033404b80e7025e00dc452890f00421dca073c097006e22944878011215a11540a94097806e025c09b8718812f025c45f892f05a20b9c04b88bf01ce20140b18107023a24bc79b892082c7025c45f8a0d01ce2014083811d0a3e24bc168801113ee10b420a82e7124200845a58181073a32dc18a8152820f025c49782d123b20332073c92f05a200447608eb9140203dc22d8152812f041c073809701c612f2083c0e7020e42fc0a940e7820e054c0b189232176039a0b1c92502a6058c01087db006e223c07b818586d60bb20b1c1370e32249442182a70381041e22a801081cf00dc44740cd812e24a408389a9143600dc07188b8812f033449780cd006e22fc1688107135a15ac073811d012e058c38c8fcf1da23ae41be843d01e611245004163806e22fc74281db21ea46344c340e7a212025a066c0cd020e04dc38c8037114a3ccc44740cd826e058c26387190a0a159c04b82531f0a27cc2c2858303be068c073852b009e0a140dd80cd000234c41064163812e442408e41378022162c6f48010812f00440c280971d321c640b185670a0a3f8c2558037026d058e04b84ab006e0a9445f4097823a025c0cd811d02c6025c0c2884301cb159c2488f591fca3ae419d8e7506b235cc072850b0a1204d40814163823a025c0c284c3002207840d5858b02c6140c29d829f0f0608e46a284fc82c700447428d23037e07040b189248383004422a909b02a506fe008858b1d0a0a7c1aa85410816058c2448924812f061401b88bf106606fc38c84c7012d06fe01b88bf06a600442c5823b111e348c281904f0a7506160838184837714142b385850a52160c0d180e70a560a1408541ab898e07f20c2c8570356047401b8185114906ae24584ab0549067626b8096833743544344185a062243a0c0ca010b423c32083cee90021019e6dd8d35031d0046033811d0b7e0042033c011095600dc6708136802307cc008806713561c64510892d00033ccc00040e181e601b40c740db9ce20e5483d912080cf019c4018039117a036c4ff80fd0072041a06dc067100600e445e892d012b3ae407b844f00b9019e06d811d012a26140088719007222f44969001049617ec88081db00ce3e1403b40db8072038445e4095807222f404a80db01c308f449640db81c2219a04ac039117a0b4c00880db05d2173407981db012a3edc4fa84a300da39141ee837d0892094206dc0db16ce0c6a06dc039117a036c433892d16ce40c408e40db81b6288419980110e323eac03b817f886612846e840db86ce0c444968039117a054c856844b13fd02767e99070802307cc04e892d144215a40088a0505a206046b489fe813b05fc06d811d013a12442398076830341944968a2113560cec2b48011140a2ae40bf841b013905fe49680db023a219c01b8f8681b724b406d8011140a386c5058a210ad211d48cc858281b7386c5058011140a288423a80da82fb40f40a8d05f061e0ee470a40e1a312047204ec98500222814496831b1c36282c7fa8a20802307cc04e886708c20b940bf8173030204740f08185063239ac0af862302f605f400889332255004608e86b513fe09441ce84b5203a30e424a849301c203fc0a885db0021061604e8867030204740f08fde8303061c0bfc17f100502760f9809d0302061c18d4181813a200c4c282d31d8228844ff8c6f20ca26aa074c2bf0fed0276735824b013a26ac2c982c316a2406a04ece6b01d204741628803023602744ff417f925a3af47d9805d089e27fa0bec5dd041105ee16f8d1482f32264104416d862e2c8a0b3c269040d05764cc81e11145056624c8def097505362858102829313d46164137854a223a082c49b04963a1c6ff40e39fca34441fe833b05a20d5c1ac8e851a0e03240cc8104819b03341fa80e2826305344df812f137a270c28281371382269426f8451026104de0a68913134a26fc09789bd09be15ac2b9412f829a26fc4d2812f138213a40ac412f806e26940a689bf08a205744dd84e50942356c0b381db025e) (ReplayFast.packedGroup 6 0xdbc1fc83be805700ac0064023801a156c2ae8023163e004459183b1234a2c6a015c03b2345008e2ac80230ab62c8c052800d01ae003c269845321ed008e2ad85590aba00ac212801116460e7458d8513021100362ae855b001a00c4011839d00530f7c8c28cf0801b00c4027804d0022011c011800d076a012c57a855d0ab61564008842505ee12041da802915ca04e47a1817300c2087473080550e121eba025c011008e008c018804f009a00341da8af5009e15642ae845f028a004402380230062013400683b50afa23d402681990ab2157422f8133009e00440238023006200341da8d9b0b4a17248d4400d801e15642ae8b1115de0314006842508be04cc0a28adf1e3e2b5a006caef0ab21574025845f1bea05140698ad7001a2b0a025c04b07fa0fe459981491655012e5778adf0272108c215800f16220044025851f0ab615640298b331662044c593829d016e06942378ae916ee2cac2318a3315ae051402e84e70f35014e007857d1f4d01360238ae31672003c58a80110ab615741da8b2f1f920dc41ce8af3158e411c1e681390099013e0088047009e0ed4591404f808e003c2ad857d0aba2b745878b1b1f920dc41ce9047158247c41e68afb0a32096c16d404d861a2c02023cab30062008c007855b0afa15642ae84010022011c212839d155a14ec55a8053101a0422023ca9b0ab2157422f8aa902660684026800f154e051454f8a9901923d3c6a3800f004615f429d85130046003c2be853b154e44c46a2801d155e3a5c1fc8aa304f60402018c0230057003c8de402380460042013c7b901f62972011c027001e08c42ad855d0056008c5568371208d008e011802b15620ec455a402b804600ac0238b2d00622cd2023c55b0aba009c00790971b9500ae8da804f004f00ac02c8047004601a42698b351676009c581821d1645009e292827f0ab6157401383b316620e747e483cd1a962b22013c0270ab2157c29283f704fe156c42c81e108522a22034c04715690166023800f162d011e0078047154e008c5898049876e0042023c023008e148c29384d3166d011e02c80230ab615740088031076e2cb46e584d3073a3f240238b37079a2b140248afe80b3008c2ad855d1562149c0088031155a0e747e48dcb09a60f3454b8047156e2a84024c27f1a9500ae2a8829b13e1008e02c8023001e156c2ac855d0abe004405282370462085405c840109a602fc101845f0056376c034812301be10c47068dbd0091037e007855101a60ae437184fa817f0514188806b8802102c03580d31ea901ae0c784530aba156c2ac80110abe01ac2df84e9121101ae008855b0ab2157c1b6919f09ca46bc03540b980b2008c00782310ab615741ce83df0ab202942a884d309f101460078051157e2aec12a8abc80b3016459c8ab50046003c58b8b0315ea2cec13f83fd01be2b9202cc0230806003c118805389a63a5c00e83ae809f003c1184023a366013c0298023156a076c10e8b090052003c58b855f15ca015457a8139017e18b202ac00f162e03142be81332292015447a8dc715e9008e0298401009e0044007855b0ab20ed405280b9043a130c5518a9b004645241888a99153e053c555829d08a61f641a740238022013c2ad857d0ab215742af820300d217d4011812300b203ac882843080a7013c0298aac8173156c2a88559014a087426a40538022156c2ac8b31014a08742618adf00a6080c09c8aee80a7003c5888b0704f60314099914920ea2b5c5778d011ea1013e02791b31635013e5548b2300870ed4008403387a628e2018c3b507622ac2007c031009e156c2ae8033058e02e4007822115522c8c6ad8da500a60eac6af80111b8a114c1da804307462c6a029c0f10021003e02783ad006236c400880b9006600c4007831108a61f64078400f801e02e40188ab516462c2457a835d01862b942e88b28801f15642ae845f009e00c415b80330aa213542ad85590a6e0eac05c82bb0afa15742af848d1b8a003c1ae8227083e014c0918309025e2a6409c8acc80a7156c2ac8537002215742af81730746055403490ab07da13d408e8053076a2bf45938ac3161a041c583411d95422a8c54b8a9f15562a9405e8107850a16e2034c069076a041a034c4b9155a04ec56b400f8afa15742af8043046601a489e800f149902e601882c70066013c1168b23075a36c405c8d35008603566dd818e817300442ad855d08a6017c3ec8dcb163e0ec458d40438ab615f42ac855d0abe048c08e4033859200c60278031006608844064033809e00c42ad857d0aba2c8c8c2880d218200441118aa9076a2c6c1ef839c8063010c027850100620b3406a80b9006615442be801101e208846ed84d50266114c281812115ea2ad409b8d8f0b4a05142e48ae51ea223d2090c5590022157c09081290b7e43ac177919e8253156c2ac9165151104862ad855909ca13a44ee888714ea105c83c40f196462c7c1db8aa88063154401840338a02154406c8033225a0b32021c55b0afa15642ae855f01e204a40d28153062e010c0b68aed15ba123429b8dc5026a388c0904153809e03c42be812900220eac0d281910ab615742298d5f02c605bc0ba8b1f0a320ec40a94175834a156c2ac80f31e7a2c845768ae702ea2c7a0b7c1330022156c2ac822d1c8e05140b78a9d1562)) (q (ReplayFast.packedGroup 6 0x3852015c00d1ab2126c735802b224e07c470a8e4520c2016452680030e610166001849b1f8d00ae001849b1d0e46143148dff17ee11c2006c00d00b2019c3b1802b00d211340988037115203ec34c8e1480d300ac22a8059001a271c034801100b2003409883850ec600dc78688a880b33ba4015400d806e0164006889480d71dc46e88e49012e147202cc00d00ce084c035800d00e20cec2b480370cf20d642c38d730b0a06cc0d4827f00b101ae0338071067600346878212801b019c0064069889a00aa006c069012601c485f8069012606d4006802b1e9601aa04ac4df0021024e0158093012a115c4a540958126026c050823d14c1024e0498071012a252a04dc09b00d200340f080a120620bb407d893c8143115c015409ba18e0036049809b001a00840388095127a42ec034409b812621fc0388069217e2122034c06901361c440f080a080d301a40ed80a19d0a1cfa04dc00d004201c40158e950e7e0256168833b012a42fc3c58e751a0e0d5c1ac8d1104f611dc8ac8102812b015c856879881271144015406788aa00ae0388e61005501661fe812680570164008809300ce29ac53784e500560c745164093805628b40338a6b0706076c04982bf04ea01b41ee840b082215042c88a62812700dc46f802b145a019c535888103c201d6173854b005a12d2028c1e1074d00b61c18010805700340168a6f0056061c535402b80a22644006802b11021e3c03a402b80a200ac4c84051805a29bc006818714d643c4028402d805a29ac033c5ef00b3410c03a402d805a00c62728010805b003401680310f26076c35480f3014220a446f402d805a264402c802b110101660168991001a086c01b800f11bd00b6006802d00b2019c043888106fa3c3c03ac03711bd019e02c8067001a0fac03a8edd012609347f080b6812701c42758881009a14ac14f80c680eb147c00680ad00ea093c25482df03b247da03acd0902b63be40c7406780e2102c6738529051e140c715807680b300343c980519102254401b903111bd01362818098805b0034897800d095601c40168b570c621c0c84283330662056c8f985030b0a15a44a8402d801a021c12583250c620a7c842852b1cde140c422400f8136340a006c02d00a2003c02c895114de0134006405588260042007c055005a003c01b845d11be00b4007805508ba0034038895100ce130c0714067801a01c40078e1b005a29ac4a880e500ed00360068055001e00b422e89ca80ab0154016800f08a20172027c385002100b603a800d009e00b411e8914805b01d4033802d01261f8472b893c8127013403a402d801e013c70d802d00eb01c40078037001a22a42df88d91c36237444a833b1fba0c1c46d8d59107101ae74c894e80ab0154033c44b001d016601b805100b10156028803700aa016602c88de80ab04cc02a8037055e014402c8f8f14850156028805910350146228800f801e3a64028405381ca038a028c00d00a2272c006805280a300dc0288a63040e013c83e8e4480a3016440d800d20da3432027cce10b7e2532007c04f00a2003c4c7800d139220640d88fa100e1003e0388055001a019c00789ca80cf0034027803700aa25cc3fa88a905a6019a02ac051009e0154038805910361f8422a90bf0df10166730807080ab01c40d88fa1204a2412028c037040e00340278351138a20546378070809f01540288059006e081c0278ebd08aa1e62034ce450f350156027805900a2003401b806900aa22a2034c00d05a20154033cec1089a04c202cc04f00b2252a030c32b065e0b3c0a5822f05cd016601b8895001a24544a781b11a1a40dc19988491c820d6c167829f04f101560d88ed500e101460278051129e33845374051801a01444e5805399c22452028c07100a20cec6708d0d14c501464a58951206e16fc424811f1299013e3f080370f9200343fa8819009b0004038404b800615fa015c0372312237a006cee9001a00ac4a8881b006e025446f4031806e237c79688808057003477480370062237a006c071001e3ba4015800d14de16fc53440318126206a006c02b006216fc1ba916d001a299a018c0371dd209b4869805c805700ac81e802d847a253a015c0371dd2237446f85bf207a2362011c4a90032093c16f817b03ca4012007cd7b0021003627080108007000c00685510046003c015822509aa01d2015c00f028e0032007c02d0056008c0078dfd0006003c2be853b00d62c8a016c003001e15f429d8023001a156c2ac8b2315ba143429b8519026a2bb2015c1430019008e001800d0aa215f42ac855d00460eac26a821f091a117a011c02b0022000c007857d0a7e156c2ac855d014a351459d8b17166a2cc41f385250b1d000e011800d028e00440168023001a003c2ad857d0ab215742af822b1b76049413a8d430062064c5678ad304b6089400188f5052e3582001c00f04ea156c2be855911ea2b3c5698ad7000612bc12d8886808f03ec09f4031801a15742af8141024500b60168023001a051c7ab402d8aba008c006800f0afa157c24680d7028e2e1c11582251b76019c8b7827500c2028c1f684f500a21bbc5698ad711ea2b3c5688003095e00b2011cb2300460044006857d081200ac58d83b1163e143406b851916422bb456e842f1ea20f342e5860d0b663d0456083e1163a) (ReplayFast.packedGroup 6 0x39c00681a3066e002c2c382a1011e001c11984b503b603a4686814281cf0cdc838854501cd086e085807107ed084608583f7015208440f141a38512058a085c10b02c6068c15181dd0502068c08582a30435068e73581a28503013411c82808437077410d81628347058c0d1804d0472092c0ee8281a2760762108c28102c5068e0d18207089600340b181d5087208440ee821ba32207620d1c00d02c611d478580770346140c14541a382c6457c14a81dc8217058c884800b04a6086c03b8f6d0ace124428289f309923eac785852b050a068c140810a85470804884800b054646fc00842a38a06457a073c0e70ace01da14dc20705360a8623a812685370fdc10382979a3e004214acff503b10846125804d04220eec235814b065e0ccc84881d88423084477e84a106663eac03b428b8b060a262b481d8850f081c0b18fc303b10a067f281d884fb004484c84e5001509ee86d800a84f3078484f850307e6463a102ce2b00ed035e06b820484ef03340a4427381123e0a134c1e503620702128c19303920cf40b6410182020eba0bec2d305a205ba0b0c1451d7205520a8c20103c220d2082c49100ed0226082824b015202240a8800681d740a40b040898152279403b80110e96076c0be866d0015008e011808507c6007c22480eb011104161258105204508c62088010820b09a41258071066604144f28077001612440ed823104a212d2118c00b13ca01dc2b3849103b612d42c282310a063554724800d094e40443fe426d85ce058a135c2e110ed09a6878824b04d240240054269802239ac006824b00e202a44f280770666136c24884ab09620e1402b800b215e04c4686813884cf3cb4005413f836204fa12fc33b0ad23d6407182d106061612034c0692355002e034800a822701a408940a180d20282026c069009904ae034812a82bb01a40ae416780d2059a04cc06901310196034806484b701a428340d180d203420e7c069039d0176034805c837301a40dc409180d2024212cc06910a1095e034874c848701a4121407780d201da128c069123d092603490ea848b01a44ad424180d2259a11dc0691f5908ce03491ba846301a4178422f80d2128a116c06904a10896034860a844701a414a422180d20aaa10fc06917a1087603487bc843701a433d421380d2197a107c06912f5083603489d4841701a44f3420980d228a2101c0691271080603488c483f701a44d941f780d228f20f9c069146107be034880683d301a441041e780d220ba0f2c0690f81078e03488b083bb01a445141d980d222720eac06911a50746034891c839301a44a341c780d221ea0e2c0691115070e0348882838301a442f41bf80d222320ddc06914f906ce0348958835701a44f541a980d22a520d2c0691481068603489a2833701a4540419980d225b20c9c06914bd06460348988830301a4429417580d226820b7c069121905b6034898a82c701a447e415580d2212a0a9c06912d1053e03487fa829301a43f6414780d220c20a2c0691079050e03487d2828301a43f2413980d2204209bc06914b504d626d801082534534006407f810e36f478b807f057e258a093ce6b0019048631887fc823f11b4006411d88de003208dc381002100d62a184b48017002c09c800b023604744ee8035001a047c2298bdd00b90476413811f023a112c005c00b02362774093811f0252048402e41298252209c22781428253002c08d89dd024f00d429e400b801600dc09b41218282209a005c03711de048402e800b12c242b409c400b806e23bc090805d023627745468a751bba04a48328a891e1601dc7fd801100160a042424121806e114c5468ddd001a113c528843911de25842b482d1001a2a3423285830a9e0eec281848f09f1046e08f8127104e047408d8887024e209c1a9812114ea0bec09f80f720a9048608d8887024e209c09084590f5904860d680f71f71046e0a28a8d0242049c4138d0d14ea046c09c4127951a04d40388126828b0d4c0fd89990f562a346378826828700dc08e88ee827f3f9c7e84137826e209c477813f00ba050607b903a827f04dc41388ef023a04cc82a41398896294209bc035006e23bc162899903f61eaa01ac03506a604e201aca75026e26640af862302f600d440f85eb003d00d602e8129027e26640af89330312188c01a413f826e29d209cc06713b904de546896109020c646b690130a7904d64b080370ad2048453a907102420d4c006846f14ea2774477814b025e00340af8bf9133104be23a846720e104a65288037217623ba093ca8900022582090c33b12c1047e01b88ee823b294407e903a822742ec47e4109997232d42318c48820f47c441f849b0171040e043824b09d60c9431881f7056242143834003800621b2080c003101d03c6001871481cb000c7e340df80063aaa06dc003200d034e00190d08197000c6f840c7800618aa062c00306c102fe00185328173000c88540a980063962052c0031e71028e0018556814302a41764069814201a40ed80370ade004466f908107ed00561ca850f002a036c1e188ce807b00f4065908680d3391403440a180d23914822809b800607b40fc81ff0936461451a837b1f8d025e6be82552219024e00190530c5501c60018e7680d316fc8724067800633ca02cc1c718f500ae015849b050e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d60338071011a01d41fb81e3054e099203ac067011a3cac17380f30a9601d40fd80cf216e02ca0b2c08d0016058c0f08165074d05fe2aa81a702fe0ca427f417f803a019c0388063001605fc16782d9033602cc21c8ec70409066e0cd808c834f0074033807100c6023400583bb034e05fc16782d903fa066c05941fd887207f4102c20102a20b9a0fec38708863ac41ed41a78776018c0a581a71c6a02ca0d3c03700ce01c4046819b0015007e00f824f23e613fc20383ca8337436c1fb81e305560a9c018852e82ff019c00e832d21f63b9a0b2c387089602ca0abc03703c5023600e8155003a06fc00e8037028a03c40e0808d02ae002c70d80010389055e00e8037028a03c402981c08253391400540f180ce023607880a9003a06fc0318129038e03c404681c2825300740789065038604a4110812f135e06fa097c10b1266042c03d817b212a0622094c01d01e241940e281550386018c00281bf08ea056c2b490730b0601dc28184a11ca21f9a00ad06f0029044e06780b28213419c463912b084e0f540bd40f1803a06fc0e081c300c611d46888154819f007405880cf037d037e24785430ae102ce00e81c7006e0754059800b03c202da059c0b300ee00dc0ea8f2303b602de74281c8816702cc09b81930ace02dc03381311e660722059c01d038e00dc0ea819300c601c40c38057001611d405990df216502de02b8063032611d46c0402f805e02dc0548004816f012c00d8597030e002c164801d0096165c0c3800b005e006c05980b7037e0704067c05302a902de0258597030e002c05b9031033102de0c3800b00c642c402e90b502f6086c25391408167007403181c7032642cc16785470dce0cb2017c04b00360074031814b005e165c0c3800b016602dc0e38193216611d468e40b7803a012c2cb81870016018c05b8eb5037d02de0f08d1308ea3a140cc40b38386015c058c1e1009e0e9a017c14b0036018c017819b0366015c2b482d10872153c235848f077602c2017c15b029600dc031802f032610e4089846b00ba0eec3ee8e21016313fc04fc329014500be054814b00c605fc0318475029600bc0e485690b0611a428185050776081200dc03700c6058c0ea82070036012c2cb808da14e0012031c10b0161006e01b820703aa058c00d802f82963ad4085401b830e002c01b81d5016210e400d8233087d006e01b820702c611d450181d4801316140d44005803a001405781890bd63b9c017800901be028c00d810d09360b2a017c555058d001600e80b1031617ac0178e8d000a01f41bb83ca800b05ec002808d09c60b84031402f831602dc05580cf01e2032c0598e09064617ac06f882500ba036c03b8de5013e254c01784c5061503c62f5817b065a15541708437119d02de05980b71c1a069a059c24d06620cbc2aa91ac816301ec0bd85eb0252007a03dc12b001900ce005807703fa3a440198e1280b70e1c313401d80f6019c00e815702b602c437290ef1b46016a058ce4100f60b6404782cf003a01c480b82b309d50076078807b0896007403d80670bd6062471f8da905b21b0a00ec11d00f6019c7d180b101663cf471185eb003a0f2c1238825021a0c5c1d2822d0211007603d85eb00e2007400d84370a3a3cd203dc07b0216092c5aa804b065e059404484330b2d01ee03d812f04e2092c737832f0aaa0ccc0448e490376140c23d427180f63e8c005812f049639bc197804d0aaa0b6419982ad011e11ec164412f82b604bc12585fb12be1ff41bb84fe825f03140978fa30592002a0bfc4751a2604da097c07b029604bc8a98503230104be03d814b066604ba062c037011d01ee03d80c5049639bc19782cf05b20ccc0bf826d20ae06aa03dc0c502ae092c25081951ba201ec7be827081e3092c19740c58496031413980891c82454c19782cf0a2a145c0ab844104d903167d180c5034a066c0d482db09ba092c13585290f22140c14f805b80b63cd2062c24b010e012c0788ed70b2e03142e942db835210540cd4295852a32f216ac0950a5503c6025858b011203c2164c19b041a014c0d942c7816602bc4cf42c585da47840be42c39d720662160c04f001505f60be82e885733ae40a942b7837e430c0d440e781ce1c4a158c6fd09690abe0b180fd028d0aae1fb805504010aa610080f703dd0a960b180f7028d0a8e07b903102810a666b18c24852b32fc2318c4c85171e84018834281371134014c44b005210b4252800b00620f7c112840b023e26bc0d44029805233c401d844f22da0a2a003d065000d00a60148295006e000c678809b1e450a5667882950726126424f429599e20eac1d0428b862e111c068425784ae06fa122c6d7028505860a2824502c10a26188805c850f43ec3f18434850b01dc09a800a850308047968834843715c47e085670776461403b421182c60fdc281850500ee068c7154127824e08441fb821b028606b422980ba8437023c7a58144842301c4093c143040e06c4108821b02c63a04093421b8286081c047814520ba0802108c14b050e04720b8c46102e10036238800c83470f140064165878e00320afc165001904ae1e4800c8217057c006409f8532027a074ce990255039e25587088023105c008408f82160fdc1088503011e02248a9408f82c6442408583f70152078c0ee821b040e) (ReplayFast.packedGroup 6 0x1134227844b005a008401e402d806e000c03d898d039a072c0514003805a019c226806f004200dc047803b0006113c02e809f04460ae204fc01102ce3ae40d9406f889a000c01d802d00ce01bc0e28011038501be03d8037089a000c01d802d00ce099c02fc20700220fda016c03b089a00b201dc44f0076164c001840b144d00ee03d844d00760064225844d007b01ec2c4403b889a00ea019c44d062e087c1a4844b0065000e01b800280670244631400380661134001802d8896165c0254003889a017c019802d000601ec212844f0b1100ce227844d005a017c0db800300de112c22480f30a1a4194019808f02fa113402e804b057609d401e835f061500ce079807b089a00ca037c0670006017c01683e506fa01ec2268fb70016029425b405f805a000c226807b089e017c03783e50137181c0c7406f80f6113400c8021089611243ec810d00de01f40eb843480df00641f6818b02e2068a02fc01920ca00ee18b821f16c900b6001844b085a00ec226807b000e002c02f802d0501017e0058edf22da01da01dc44d00f6000c225842d000e002c0378281005a113c01d805e80df196c5a1834f089a01ec2278019062e087c6594003889e000a019c0a10065000e0018037089a01ec02e806506a6019c037809b013e032c1299065011e3edc6dd80b30a5214bc0be827f22f6059c15280f7090a218c109847901b9032e226807b0016029602e816103c2081c7fc8142813f113403d8003006e0194660806f0136019c0059065006602940f08f5b02c1027615d82c48137019c832800b0e6e00ca037c44d006e01ec01080651982321400c806f0196332a037c1b90016095c0f0815d067a058a032c44d00f6019400c844b013d019622683170139017e037805f1e560914100403b80ba0aa412d802d05460912001c44f0076005c642844d00f6002c66083170072026c0168cd100ca00640014065889a01ec0058c85013600b46688cc1062e00e41a38bfd019e329c0dc825b179e40c403240cf889a01ec005802d0f01026e226805d19820c5c01c807b0016054401082a9068e2ff201dcc85089a01ec005844b089e01746608317007200ec668802d03e605440108ff903dd00ee30383a117fa00ec5b7813b18ed01ee227809b00f608ac722407b889a033c2258e7b00f608bc02e842d03d5026e226805d019e112c73d807b045e10b414c8bea80f7033c224844d019e39ec225844f00ba01ec04d80d7168901ee0c38a8300ba0c5c048809f17b600dc03d40cf888e3852059c15301633af40f3409f862e0244634409d8692087c658408d824e078a03dc2a90462059a037c1c31e56081a031c0110911017e02e8ff903c9015603d805500be079a02ac055041606ec1178f8880ab07dc0e2806303ce01bc03d8efb00aa08bc2168bba80f707140ce800a80eb4624005406380c6017c0054063800a05d48c481c480bf001416b817480ab054c75e8288806b44ec8c88239009900be0a5810b1a4e077200fce4503b60f6417e8260802b052407e816c800b006c00f80670032126c0318015016600140a58e350776027c6ff401f8032006c03180150166007c10581d1006e078c856805d104a17a40fd811b00aa3f3407083dc803f018c00a80b3003e006c21c802f02a6097c25f402f8032126c04682a71c8a076c0ff81ed04ba08e413584ff227e385200fc019033200dc11e81628037061c00c40158032222400a80190036019c444800500c6126c0ad88cd224e007a00dce430032222422585968033023400e800b00ea0064017803500c600dc00d8e430b2e017c03d90db040d01ee08c90db239a058c10084751db212141dd83cf230a041425a405f801607840a88163040e11d41188484803700dc0318075011a002c05980b100f6017c25a81e10035017e2a580df00bd01ee0598037005e00640058233070e033c0fd405f82c607841364035803a006401b807500be1284017808d0016018c04e82cf210a081406985971c8602cc00d807b01620e1c0f080350ae1034e1bb9184813b036c02fc077001600dc031805f016610e403d85671da202c475a82cf013902c603a800b011a02c4103407b8032002c0b181130355017e03a800b011a436c103801900c6058c0728d5480a3436c1fb402f80ea00bc00c80750096165c0288531021101467288f5f1262109c44f40338072014200cc075006e0064054802f0066014614d8162806709ec0464019806e02340058019005a080c8188200803300cc03a801920ca00dc103820107ee04bc0b184751d99006600c807508bd00ce00580510119006618880190222017c068401980ea113c017807b21a6023400c84a70166001400d814b1c6a0eec27f82390652034c019401980ea113c017807b22820064254801e80f7042c03d817b0bd64502072c1d90676078a04cc0310e6d01d6046800b003a01c40338075035606a404c81a5006e058c058819304fa09e415b8076813301d401b816480eb00dc04c817f00e9026601b800b00e202340d38099016602c40cd83f6813301c40d3800b011a0264072819da062054a072c27d213e09e42828076813302341fb827d033a427c03b8cdb0a060264250840b1ebe093c83380e4834f019c005808d03c640c40e8407580e2019c00e808d001601d40f0824903c6066e1538d7303b1)) (q (ReplayFast.packedGroup 6 0x3f47c6837d09820b0201ec5cd1d0a00f201fc05f03b600fc02a802f0272006c00c81c7071604a202fc0b700a900fe02a82e502da00fc0c9405582ae00dc017812680a701dc6ac800b0077013c01d403f826200bc09c8c6f03a900f60cb82ed04ba098c07f8283017a01cc1a086050b6100be002821f007a1eac017403d805e006c0ba820f02de00040d0402f805e001401b81dc805f00dc04781e303b2006c1fb8335060e051200dc037007e01c401e8163040e049c00d81dd03b23fd4017811c807b00f42e6803d0632087c029803f00e235ac6f98d0306b20d5c12a81bf038605547fa85d91ce900f601f8071007a015400d816d06a23c3402f405580a6001c01e806302d9014e01f8071007a00840298f0d00aa017c1a840639f32052202fc1a102de087c6888fe51d7239d40718d7306b211dc07a814c80ab00fc010821f12f9014e010803f00be05b201fc0531c36002c01b81e3007e083c0d5803d043e37cc11c82b11c36002c0ed81e120460702029c1d1035600fc107820d067a3fd46f580518296047201fc021000d00f601e803f03820144098403f807a00dc0f1837d00a6006c107803f0b99014e01b803d03c6094c098814f1fae001c107403d86fa00dc01e801b00a605b40ea805f00aa071a02fc0cd032501560b6807501d21302029c03d009e061c0054051a2120b0201fc1db03c21304005403d80a60154028837d006e049c01f804f001613040ed82eb000e03f401e403f800e00fa01ec147029200f4169809680a3014402ac053006e064c09c81d518de001c0b64053806e00840478053032605b4637813880a7008401b808f00a6015400a81850291015601b808f1a0600dc02a808e80a7008401b808f00a6340c02ac0cd003d014e1a880519c360b02022c19303923fd402b403f830207040e181bf04d23e8201ec5cd002a0bb201dc0311f8900e60b781491f6605b2019c15304863faa016d1750041008e10e8eb903a1008600c8089003a092c8a98e4105c2008401180ab02420afc8894023a2a614541fd82b5005a0c92010c24b017e09ba00cc24b003a00cc3f180390032011403b851b09420b8416f816909fe10dc1bb80850079006601c803321f6007412580191eb6444c01f8631210a1c1c28d829d09fa2e241f1920c803300e401987e306660074011824b006e180c047855509f6140c00c85850042064a01cc033003a008c12584eb064a43bc3e78229044e0bcc0684033803a092c77e915306560cbc27884070072005e125832b05be0b848a98efd080e0cbc016803302be005c0428874802f022c00b83ca8067092c19582e122a63bf4203832f032a05ac67c81a3222500b6125832b05c20cbc0288efc8047092c016855505c213fc019832f0076008c028c0ab00f205ac09590848077092c2aa84fb1ba200e61928cf9057a01ac2aa824b09fe0654189815e8067092c016855509fe43ec0b4811d004601ac1894023804603aa016c24b0e0e39043e780ad21de0a74889832509fa008e1e18022804303f416140198042079a003c0050006001c00c802d00ce00e470d8033001500e670d800b000605540a08fd9039100ce17282d10066014c0df801f1d9500ce17281c1043a3b2a016c0190152000c00382e5005a073c0a081b303a204fc0aa402d800e000c168802d048242cc11e800a805b3ae400340298872037c2a740198032054c001800704763ae200cc007003200a40aa81bf00020702014c00705ca000c014801f058500a60018007003200840168029000607247ec800a80530b940e78fa903a20a9c014402d85ca000c000821d1d7100a679180770a0a0b52010c147028200040a740198032008400382ed03b607840944021800e000c120800300ce01a417281cf003e15a4010858308ea00a2015c20901fa07ba014c0110a5200ac018800a8043000c281850500ee008400580310016078478784b3045a152471583bb1db2068a010c4a11cda07c41bd849e803f0abc0c9401982aa000c00382411d71001e01b8007011a46640b181d90ad216141998007011a164c6ca4007800e02340018143028a058c00c820703b215a400f805f0909007e0d7805d02c60fdc24184750042084400f86d7040100862c2852d06660c9a00fc3f7042208cc100801f00150066033808c800f0234033820700c60fda001c44d00f6112c227802d0066001c00c90650122000c0ec81631daa078a001c44f089a00b40039065062e01ec001828505b2043c8a14007805a1134227844b000e00848328091062e0d2410f8c62800f00b4226807b00060a148b68007089a113c03d800300160c5c1a4821f012631fc2578caf072e00a4032804916b6074c7b04033805a1134227805d089601ec00580330042006483283170692087c0498c7f03c2070c68781c0806700b42278039015200ca01cc44d005a113c03d800b00060a1486d8473007500b6226807b005a002c0018031006e00e2016c003089a01ec005803102a600dc1fb844f00ba00840584007889a113c02e844b00f6002c0018031000e00dc02880210059014602a83f6800f113403d8003000e0a147fd8a3513ca46146ad83ab065200f61e5811c807700dc0b0403980a20712016c44d00f6002c0018031000e08940f3822f1ff1000e226802d007600e4047800303b601ec39b800a8077) (ReplayFast.packedGroup 6 0x3c216801f0049011e010803700fd010602380050081011e01587ae808300ac3dc800300761e5a01ac033006e23c409a8491006e000c46a804f096100ce019801900561ed2019c019006e2a1c47b800300662962018c019006e000c0158061000a00c40238041008600ce0278f0c8063000c0308033003600d200cc073004200142618031085a021401282310022006402f80e3126d00c60018031006e01c420580750056015403e809b1a350156015840b000a00dc02a91db0e1a45bc7ba8607010e085c03740558056102c00283ef1b76020c0438055051a031c7b04087806e08d411b821502f101d60438f17222e0dcc438818e80e300c4010803700e200ac03f40718042001401284d9006200dc034802b024a08d411b82150fa901a606c8054806301cc00280210112002401080050006009403a802b006e01c403480310f9902260088009806e000c0158008806300c46594085806e10b4060802480e700ac039408192ae00ec4aa4073800600840078037040e0014040800b00e5020602b80371f1e081a03fc087101644f403f4071806e048c5f7807117b501ce024874100021e8a034c70f025a0cec034807301f2018203dc03f0022018a03cc207002223ca03bc0ef0145006600f800e802f07b400c4007802e001a03ac017050d01ce00b829080e3005c145406f802e2442036c0170fd501ae00b8a52800b345c0024069802e183a033ce990009019600b886a80c7005c4e84061802e04c202fc0171361017600b89da80b7005c4e74055802e0b32029c0170ecd014600b86f4809b005c3b54049802e1d92023c0171159011600b88ae8087005c3b44041802e276201fc01713c100f600b885c8073005c4e94035802e27a2019c01713bd00be00b89d6805b15e40024029802e0fa2012c00508aa00142288c69004a005c0028037005202ec0168beb000633042bd858b05fe0a2c04a85f11e46076c742812c804b00b406a8c6916be030c0168beb004a00a478e8c24805b000c6608029006e048c016802f196e3b8c02180e716be0fbc04187ee805f20fc30380ed037900b666080371a8a00b40578b8716be010c08f8cb700820a52016c3af00063fba014c029052600dc00181331fde2d7c6608043020e32da014c03705322fac0998003024a048a00fc011147d003e0028e99001d007602b800b0889003e01b8003003a05cc1038057001e007c1be811b2212221400b8a7f13ae0a9c1838f4b142e00f200fc00500ae081c786801e801f001400b8057003a081c53f8a77009e00c478684b70f4e076c0f08885062a32ec1ce800f02060d4200ec2071046000c00e80fd1f1d007e22a87a6803b007c00e8941002e001401b801f02623a6422a845100ae04b44a29037108e07e40fa401f803e00a43cb802b88aa0012014c005027a005c8128130803f005c09881ad1daa007a011c0111ca9007e099801e80431144002401d800a04f4002801d08aa007e01b88d50e1e3ae44a4401d806e007400b813103623b5400f4009802e0bfc004401f802e04c40d8894511260e2c6378359108e0d6c4818333053e092c030401d806e007400b8005026206c476a8893108e1154096813e803b005c09881b109120014205849c8037013c7e740198c02103a00bcee90009005623a8d45023d002e0408206800f00dc003805701f600240058fef14f204d49088a72801700dc0928b3e801300dc1a18014800f001c09a80090016293a00ac12317b5002e72281db2179002601b8009008e0d0c0928b3f1fde33ac5b0400981f6010c222400794aa27840da804700923952002c0030016001c01b800503ba00240b1803503b1002e0628005803a002c00b818100320aec00d8351001205b40028149002a068401081db1f6e01b40c181af00ba0c441b283331f56014a00bc01b000a005c02b81e91f6606ca00bc005000e0b94004851f0496008c00f8259009a15a42c1858505420ccc0158017082a3acc192402380320274003401d84a6001c00e4021801605b40028fa50291007600580050071006e033801880170b4c00582e9000a0064033806880170014172800b003e340a005c4810632002c128804500a235aa005c009000a3f5c01a8140800b00148848005003a006c0b681a10032019c1a88009001600840c88023090a016c23a83bb023d0086002801d003605b400c82bb1b7a076c05390b900b9006e002878f000a002428f801900ce442400582bb04a60d4c018845f004208b41ce822f085a14bc18881df18ea03242fb83a906c9001600c801b16ce006c2f785cd0012001400d8351034200444d7811f0936068c743402386a210540c8401b8036008600480990015006e00581e1001200ec0e34009801202a400c4009803200dc09b83f70012019c0dd82530352054c16885690052006c0ba80f1005a076c019401b80a235b2004c03707ee001c0ba82d30012002c12482e68013001c0ba8153035215a419e913b047e002200cc01b004212fc011802f0036008411d8d03003205d2011c01b005e008425f823b1a06001c0ba402180aa0b940178023004200fc02a802f00be3e940a3405f805e008402a800104b20bb2010c03f005e01540ed8021000e076c172805f1fae3e640c0837d0982057202fc147029241dc0f2402180aa00bc010805f04ee051a02fc055007e))) (q (q (ReplayFast.packedGroup 4 0xdc010806700161d144a190b91135002e01b8e85040e01b403c8488800b00140008067004200dc001802b002e007c81f85e90026002c00a80190036335c3e88f5d211a02d4080401b846a00a41d740199b76474200ac0010006005c01584c11eea045410c80ad22dd002e00081f9022e0452002c56700560014003c00100ce141404a8cc30ede442424d805900d643da002c02b00ce0084002874712ae005483440058676001401b801b040d0016033802b0006344400a8057215a1e8a000c02b000e0014011801900420004021804900a60134008828e8003001c011800300420014005801900021e8c00a8d108003001400380370176008c001800100171d0c39e803b0e8d001e01080050006002c003808100ad001e00381b50046006400a84868017001c01180190ad20cec005801b802a161a005c0370042000c0054007800a0084001801900c2001c031805b003600e2003c00300c200840118005003200c400a8033052e001c01f805d1e5a124401e8ec9008e017a019c297001100c601b8085008a0a8414b400b840e002c75c4023808200c4010800f000a00cc0118a8a80670084002801f006600c40078041036a04cc01a800300aa011c037884d1292013c709406fa06242b443e40478006011a02ac003006e048c3878bda803f) (ReplayFast.packedGroup 3 0xdc85c8044801300040ff800500060184010802b00ce00dc24c8ee306fa00242f480b900ee002c012800d003a00447868044801b0124008804c801700dc1f280d70312067c0bb80508013000c0ac40058006002c00280090002126425d837d1e46076c0f88021006e00ac0ac85e900ee003c008802507be26bc006400f840e00748c340098002001424c81f100ce0084004815901463c142f4400b80420004002800b006e126425d837d00ce003c009801114ba23ec01580270889004e002800109320084033801f0bd201dc05c800f097600941f2818d091200ac032400b80ce41bc00f4005800a000c015801503b6)) (q (ReplayFast.packedGroup 1 0x52001c0010056019c01081f90012000c01284d901ae01a45be4003801200140158067004201ec0068003000e0044017400383b60014001806100ce) (ReplayFast.packedGroup 0 0x9600b400080031e46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25310 : (runProg 6 (evenMask 217) (s25310,get4 s25310 0) p25310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h99 h100 h107 h108 h110 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u99 Z2217 99) 107) 108)
  have u111 := (R u108 (R u107 (R u99 Z2220 99) 107) 108)
  have u123 := (R u108 (R u107 (R u99 Z2223 99) 107) 108)
  have u75 := (R u108 (R u107 (R u99 Z2224 99) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4999 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R (R Z5671 u100 100) u127 127),Z907,Z907⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z7178 u28 28) u75 75),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3547⟩,⟨⟨Z290,Z5290,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5852 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2454,Z7531,Z2454,Z2454⟩,(R Z4315 u91 91)⟩,⟨⟨Z461,(R Z5420 u91 91),Z461,Z461⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6390 u111 111),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R (R u117 Z2771 117) u125 125),Z4749⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5526 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1723,Z6892,Z1723,Z1723⟩,Z3231,Z4849⟩⟩,⟨⟨⟨Z35,Z5040,Z35,Z35⟩,⟨(R u84 Z1001 84),(R (R Z5707 u100 100) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2059,(R Z7247 u75 75),Z2059,Z2059⟩,Z3757⟩,⟨⟨(R u7 Z312 7),Z5333,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7652,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4427⟩,⟨⟨Z488,(R (R Z5443 u91 91) u100 100),Z488,Z488⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6558 u28 28) u111 111),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2884,(R Z4787 u100 100)⟩,⟨⟨(R u7 Z723 7),Z5584,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),(R Z6930 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3326,Z4883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5209 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z5752 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7338,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z4041⟩,⟨⟨(R u7 Z338 7),Z5366,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z6062 u28 28),Z1222,Z1222⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7761 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4551 u127 127)⟩,⟨⟨Z586,(R Z5467 u91 91),Z586,Z586⟩,⟨Z1579,Z6739,Z1579,Z1579⟩,(R (R Z2930 u116 116) u118 118),(R Z4806 u91 91)⟩,⟨⟨(R u1 Z817 1),Z5615,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),(R Z7000 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3386,Z4935⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5246 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5817,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2295,(R (R Z7434 u28 28) u80 80),Z2295,Z2295⟩,Z4115⟩,⟨⟨(R u1 Z392 1),(R Z5396 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z6214 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2674,(R Z4691 u127 127)⟩,⟨⟨Z637,(R Z5497 u91 91),Z637,Z637⟩,⟨Z1641,(R (R Z6845 u28 28) u111 111),Z1641,Z1641⟩,(R u57 Z3019 57),Z4828⟩,⟨⟨Z882,Z5644,Z882,Z882⟩,⟨Z1954,(R Z7077 u80 80),Z1954,Z1954⟩,Z3470,(R Z4958 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5013,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R Z5687 u100 100),Z915,Z915⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z7200 u75 75) u80 80) u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3632⟩,⟨⟨(R Z294 u69 69),Z5305,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z5860,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7578 u28 28),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4343 u91 91)⟩,⟨⟨Z469,(R Z5425 u91 91),Z469,Z469⟩,⟨(R u84 Z1431 84),(R Z6442 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2842,Z4770⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5540,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1734,(R Z6898 u111 111),Z1734,Z1734⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),Z4857⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5046 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z5715,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2072,(R (R Z7256 u28 28) u75 75),Z2072,Z2072⟩,Z3823⟩,⟨⟨(R u7 Z317 7),Z5344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,(R Z5990 u28 28),Z1202,Z1202⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7696 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4451⟩,⟨⟨Z492,(R (R Z5449 u91 91) u100 100),Z492,Z492⟩,⟨Z1490,(R Z6594 u116 116),Z1490,Z1490⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4792⟩,⟨⟨Z764,(R Z5593 u100 100),Z764,Z764⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z6957 u116 116),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,Z3353,Z4889⟩⟩,⟨⟨⟨Z87,(R Z5214 u91 91),Z87,Z87⟩,⟨(R u117 Z1056 117),Z5772,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z7354 u28 28),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z4059⟩,⟨⟨(R u7 Z342 7),Z5374,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),(R Z6094 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2635 u179 179),Z7775,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4623⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z5472 u91 91) u127 127),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6759 u75 75),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u57 Z2945 57),(R Z4811 u91 91)⟩,⟨⟨(R u65 Z843 65),Z5629,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R Z7007 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3422,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5257 u100 100) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5825,Z1108,Z1108⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7448 u28 28) u80 80),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4223⟩,⟨⟨(R u1 Z402 1),Z5401,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6262,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2683,Z4723⟩,⟨⟨(R Z646 u69 69),(R Z5506 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6851,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u57 Z3031 57),Z4833⟩,⟨⟨(R u84 Z891 84),(R Z5651 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1972 u110 110),(R Z7128 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3491,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5695 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2041,(R Z7222 u75 75),Z2041,Z2041⟩,Z3689⟩,⟨⟨(R Z298 u69 69),(R Z5316 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1165 71),(R Z5867 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2509 57),(R Z7592 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4371⟩,⟨⟨Z477,(R Z5432 u91 91),Z477,Z477⟩,⟨(R u84 Z1437 84),Z6502,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2850,Z4776⟩,⟨⟨Z705,Z5564,Z705,Z705⟩,⟨Z1744,Z6919,Z1744,Z1744⟩,(R u126 Z3304 126),Z4863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5056 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5736,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2079 u100 100),(R Z7286 u75 75),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3854⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z6010,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7736 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4489 u100 100)⟩,⟨⟨(R Z519 u43 43),(R Z5454 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6622 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2912,Z4797⟩,⟨⟨Z774,Z5605,Z774,Z774⟩,⟨Z1830,Z6973,Z1830,Z1830⟩,Z3372,Z4895⟩⟩,⟨⟨⟨Z141,(R Z5223 u100 100),Z141,Z141⟩,⟨(R Z1070 u69 69),Z5777,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7368 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R Z4075 u100 100)⟩,⟨⟨(R u71 Z363 71),Z5379,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z6118,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2655 99),(R Z7810 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4645 u127 127)⟩,⟨⟨Z624,(R Z5486 u91 91),Z624,Z624⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6784 u80 80),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u121 Z2951 121),Z4816⟩,⟨⟨(R u65 Z851 65),Z5633,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z7043 u28 28) u75 75),Z1928,Z1928⟩,Z3428,Z4949⟩⟩,⟨⟨⟨Z268,Z5263,Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5837 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7453 u80 80),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z4247⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z5407 u127 127),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,⟨Z1317,(R Z6330 u80 80),Z1317,Z1317⟩,(R u117 Z2757 117),Z4735⟩,⟨⟨(R Z651 u69 69),Z5511,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6884 u75 75),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z4838 u100 100)⟩,⟨⟨Z897,(R Z5658 u100 100),Z897,Z897⟩,⟨Z1977,Z7137,Z1977,Z1977⟩,Z3503,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5033,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5700 u100 100),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z2052,(R Z7229 u75 75),Z2052,Z2052⟩,Z3696⟩,⟨⟨(R u7 Z307 7),(R Z5321 u91 91),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1172 71),Z5958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2535 121),Z7597,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4403⟩,⟨⟨Z484,(R Z5437 u91 91),Z484,Z484⟩,⟨Z1447,(R Z6534 u28 28),Z1447,Z1447⟩,(R u117 Z2863 117),(R Z4783 u127 127)⟩,⟨⟨(R u7 Z714 7),Z5575,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z6923,Z1757,Z1757⟩,Z3317,Z4876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5744,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7312,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z4011⟩,⟨⟨Z334,(R Z5358 u100 100),Z334,Z334⟩,⟨(R u84 Z1215 84),Z6030,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2596,(R (R Z7745 u28 28) u111 111),Z2596,Z2596⟩,Z4527⟩,⟨⟨Z551,(R Z5462 u91 91),Z551,Z551⟩,⟨Z1558,(R (R Z6702 u111 111) u116 116),Z1558,Z1558⟩,(R (R Z2925 u116 116) u118 118),(R (R Z4801 u91 91) u100 100)⟩,⟨⟨Z779,Z5610,Z779,Z779⟩,⟨(R (R (R Z1839 u35 35) u44 44) u164 164),(R Z6992 u28 28),(R (R (R Z1839 u35 35) u44 44) u164 164),(R (R (R Z1839 u35 35) u44 44) u164 164)⟩,Z3378,(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5236,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R Z5782 u127 127),Z1082,Z1082⟩,⟨(R u108 Z2281 108),Z7391,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z4099⟩,⟨⟨(R u71 Z370 71),Z5391,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),Z6150,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2668,Z4663⟩,⟨⟨Z629,(R Z5492 u91 91),Z629,Z629⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6808 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 (R u121 Z2992 121) 126),Z4823⟩,⟨⟨Z859,Z5638,Z859,Z859⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7059,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3445,(R Z4953 u91 91)⟩⟩,⟨⟨⟨Z285,Z5270,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5844,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2411,(R Z7491 u28 28),Z2411,Z2411⟩,Z4281⟩,⟨⟨Z453,Z5415,Z453,Z453⟩,⟨(R Z1337 u94 94),Z6358,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4743⟩,⟨⟨Z657,Z5516,Z657,Z657⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6888,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u108 Z3116 108),(R Z4844 u100 100)⟩,⟨⟨(R u84 Z903 84),(R Z5665 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1992 7),Z7158,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3519,Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5000 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z5681 u100 100),Z908,Z908⟩,⟨(R u71 Z2013 71),(R (R (R Z7192 u28 28) u75 75) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3550⟩,⟨⟨Z291,Z5296,Z291,Z291⟩,⟨(R u7 Z1143 7),Z5854,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2463,(R Z7537 u116 116),Z2463,Z2463⟩,(R Z4319 u91 91)⟩,⟨⟨Z462,(R Z5421 u91 91),Z462,Z462⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6394 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2825,(R Z4750 u127 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5529 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1724,Z6893,Z1724,Z1724⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z4852⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5041 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5710,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2064,(R (R Z7248 u28 28) u75 75),Z2064,Z2064⟩,Z3765⟩,⟨⟨(R u7 Z314 7),Z5338,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5978,Z1191,Z1191⟩,⟨(R u121 Z2547 121),Z7654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4431⟩,⟨⟨Z489,(R (R Z5444 u91 91) u100 100),Z489,Z489⟩,⟨Z1484,(R (R Z6562 u28 28) u116 116),Z1484,Z1484⟩,Z2885,Z4788⟩,⟨⟨(R u7 Z725 7),(R Z5586 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z6931,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3328,Z4886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5210 u91 91) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5766,Z1051,Z1051⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7340 u111 111),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z4043⟩,⟨⟨(R u7 Z339 7),Z5370,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,Z6070,Z1223,Z1223⟩,⟨Z2613,(R (R Z7768 u28 28) u116 116),Z2613,Z2613⟩,Z4571⟩,⟨⟨(R u108 Z587 108),(R Z5468 u91 91),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1581,Z6743,Z1581,Z1581⟩,(R u57 Z2939 57),(R Z4807 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5616 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1903 117),Z7001,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3388,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5247 u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5821,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2310,(R (R Z7444 u28 28) u80 80),Z2310,Z2310⟩,(R Z4119 u127 127)⟩,⟨⟨(R u1 Z395 1),Z5397,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1282 u91 91),(R (R Z6222 u75 75) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2677,Z4699⟩,⟨⟨Z638,(R (R Z5498 u91 91) u127 127),Z638,Z638⟩,⟨Z1650,(R (R Z6846 u28 28) u116 116),Z1650,Z1650⟩,(R u57 Z3020 57),Z4830⟩,⟨⟨(R Z885 u20 20),Z5645,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,(R (R Z7080 u80 80) u116 116),Z1957,Z1957⟩,Z3471,(R Z4960 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5015,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z5691 u100 100),Z935,Z935⟩,⟨Z2030,(R Z7210 u75 75),Z2030,Z2030⟩,Z3633⟩,⟨⟨(R Z295 u69 69),Z5310,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1158 71),(R Z5861 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2497 108),(R Z7588 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4359 u91 91)⟩,⟨⟨Z472,(R Z5426 u91 91),Z472,Z472⟩,⟨Z1432,Z6450,Z1432,Z1432⟩,Z2843,(R Z4772 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5549,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1735,(R Z6899 u116 116),Z1735,Z1735⟩,(R u126 Z3301 126),Z4860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5716 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2076,(R (R Z7263 u75 75) u116 116),Z2076,Z2076⟩,Z3824⟩,⟨⟨(R u71 Z320 71),Z5345,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5994,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2560,Z7699,Z2560,Z2560⟩,Z4459⟩,⟨⟨Z514,(R (R Z5451 u91 91) u100 100),Z514,Z514⟩,⟨(R (R Z1495 u94 94) u125 125),Z6606,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4793⟩,⟨⟨Z768,(R Z5596 u100 100),Z768,Z768⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6961 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,Z3355,Z4891⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5220 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5773 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7356 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u7 Z343 7),Z5375,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),(R Z6102 u75 75),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2636 u35 35) u179 179),(R Z7789 u116 116),(R (R Z2636 u35 35) u179 179),(R (R Z2636 u35 35) u179 179)⟩,Z4631⟩,⟨⟨Z599,(R Z5481 u91 91),Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z6762 u75 75) u116 116),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u57 Z2946 57),(R (R Z4812 u91 91) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5630,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u69 69),(R Z7024 u111 111),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3424,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5258,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5826,Z1114,Z1114⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z7450 u28 28) u80 80) u111 111),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4227⟩,⟨⟨(R u65 Z418 65),(R Z5402 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6286 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2688 u20 20),(R Z4727 u127 127)⟩,⟨⟨(R Z647 u69 69),(R (R Z5507 u91 91) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6854 u116 116),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u57 Z3033 57),Z4835⟩,⟨⟨(R u84 Z892 84),(R Z5652 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7132 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3498,(R Z4967 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5020 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5696 u100 100),Z943,Z943⟩,⟨Z2042,(R (R Z7225 u75 75) u116 116),Z2042,Z2042⟩,Z3690⟩,⟨⟨(R u7 Z302 7),(R Z5317 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5868 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2515 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4379⟩,⟨⟨Z478,(R Z5433 u91 91),Z478,Z478⟩,⟨(R u84 Z1438 84),Z6514,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u117 Z2852 117),Z4777⟩,⟨⟨(R u7 Z707 7),Z5566,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z6920,Z1746,Z1746⟩,(R u126 Z3305 126),Z4865⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5196 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5738,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2080,(R Z7295 u80 80),Z2080,Z2080⟩,Z3866⟩,⟨⟨(R u71 Z331 71),(R Z5352 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z6018 u111 111),Z1210,Z1210⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7739 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4491 u100 100)⟩,⟨⟨Z546,(R Z5457 u91 91),Z546,Z546⟩,⟨Z1553,Z6626,Z1553,Z1553⟩,Z2913,(R Z4798 u127 127)⟩,⟨⟨Z775,Z5606,Z775,Z775⟩,⟨Z1831,Z6976,Z1831,Z1831⟩,Z3373,Z4896⟩⟩,⟨⟨⟨Z159,Z5233,Z159,Z159⟩,⟨Z1076,(R Z5778 u127 127),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7375 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z4079⟩,⟨⟨(R u71 Z364 71),Z5380,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z6126,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u99 Z2658 99),(R Z4647 u127 127)⟩,⟨⟨Z625,(R (R Z5487 u91 91) u127 127),Z625,Z625⟩,⟨Z1606,(R Z6785 u80 80),Z1606,Z1606⟩,(R u121 Z2953 121),Z4819⟩,⟨⟨(R u65 Z853 65),Z5635,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z7048 u75 75),Z1931,Z1931⟩,Z3430,Z4950⟩⟩,⟨⟨⟨Z269,Z5265,Z269,Z269⟩,⟨(R (R Z1127 u94 94) u118 118),Z5840,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R Z7459 u80 80) u116 116),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,(R Z4251 u127 127)⟩,⟨⟨Z440,Z5409,Z440,Z440⟩,⟨Z1322,(R (R Z6338 u80 80) u111 111),Z1322,Z1322⟩,(R u117 Z2758 117),(R Z4736 u91 91)⟩,⟨⟨Z652,Z5513,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4839 u100 100)⟩,⟨⟨Z899,(R Z5660 u100 100),Z899,Z899⟩,⟨(R u7 Z1981 7),Z7140,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3505,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5034,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R (R Z5701 u100 100) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2054,(R (R Z7238 u28 28) u75 75),Z2054,Z2054⟩,Z3750⟩,⟨⟨(R u7 Z308 7),(R Z5322 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5962 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7603 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4411⟩,⟨⟨Z485,(R Z5438 u91 91),Z485,Z485⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6538 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u117 Z2864 117),(R Z4784 u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z5576 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6926,Z1758,Z1758⟩,Z3319,Z4877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5201,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1024,Z5745,Z1024,Z1024⟩,⟨Z2136,(R Z7322 u28 28),Z2136,Z2136⟩,Z4019⟩,⟨⟨(R u7 Z335 7),(R Z5360 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z6046,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7746 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4535⟩,⟨⟨Z557,(R (R Z5463 u91 91) u127 127),Z557,Z557⟩,⟨Z1560,(R Z6710 u116 116),Z1560,Z1560⟩,(R (R Z2926 u116 116) u118 118),(R Z4802 u91 91)⟩,⟨⟨Z780,Z5611,Z780,Z780⟩,⟨Z1871,(R Z6996 u28 28),Z1871,Z1871⟩,Z3382,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5237,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,Z5786,Z1088,Z1088⟩,⟨(R u108 Z2284 108),(R Z7396 u111 111),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z4103⟩,⟨⟨(R Z386 u80 80),Z5392,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1270 121),(R Z6162 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2669,Z4667⟩,⟨⟨Z631,(R (R Z5493 u91 91) u127 127),Z631,Z631⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6839 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 (R u121 Z2996 121) 126),Z4824⟩,⟨⟨Z864,Z5640,Z864,Z864⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7072 u28 28) u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3446,(R (R Z4954 u91 91) u100 100)⟩⟩,⟨⟨⟨Z287,Z5275,Z287,Z287⟩,⟨(R u7 Z1135 7),Z5845,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2415,(R Z7510 u116 116),Z2415,Z2415⟩,Z4305⟩,⟨⟨Z456,(R Z5416 u127 127),Z456,Z456⟩,⟨(R Z1339 u94 94),(R Z6362 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4745⟩,⟨⟨Z663,Z5519,Z663,Z663⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3119 u116 116) u123 123),(R Z4846 u100 100)⟩,⟨⟨(R u84 Z904 84),(R Z5666 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1993 7),(R Z7164 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3524,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5001 u100 100) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R Z5685 u100 100),Z909,Z909⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z7194 u75 75) u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3606⟩,⟨⟨Z292,(R Z5297 u127 127),Z292,Z292⟩,⟨(R u7 Z1146 7),Z5855,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7559 u116 116),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4331 u91 91)⟩,⟨⟨Z466,(R Z5423 u91 91),Z466,Z466⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6410 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2830,Z4768⟩,⟨⟨Z683,(R Z5530 u100 100),Z683,Z683⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z4853⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5712,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2070,(R (R Z7252 u28 28) u75 75),Z2070,Z2070⟩,Z3799⟩,⟨⟨(R u7 Z315 7),(R Z5340 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5982,Z1196,Z1196⟩,⟨(R u121 Z2548 121),(R Z7658 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4439⟩,⟨⟨Z490,(R (R Z5447 u91 91) u100 100),Z490,Z490⟩,⟨Z1485,(R Z6566 u28 28),Z1485,Z1485⟩,Z2888,Z4789⟩,⟨⟨(R u71 Z745 71),(R Z5588 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R (R Z6936 u28 28) u80 80),Z1763,Z1763⟩,Z3351,Z4887⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5211 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R Z5767 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7348,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u7 Z340 7),Z5371,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z6082,Z1224,Z1224⟩,⟨Z2620,Z7771,Z2620,Z2620⟩,Z4583⟩,⟨⟨(R u108 Z588 108),(R Z5470 u91 91),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1582,(R Z6746 u116 116),Z1582,Z1582⟩,(R u57 Z2940 57),(R Z4808 u91 91)⟩,⟨⟨(R u1 Z828 1),Z5625,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1905 117),Z7003,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3390,Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5252 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5822 u127 127),Z1103,Z1103⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7445 u28 28) u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4199⟩,⟨⟨(R u1 Z396 1),Z5398,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,(R (R Z6226 u75 75) u116 116),Z1288,Z1288⟩,Z2678,Z4703⟩,⟨⟨Z641,(R Z5501 u91 91),Z641,Z641⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6847 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u57 Z3022 57),Z4831⟩,⟨⟨(R Z887 u20 20),(R Z5646 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,(R Z7097 u28 28),Z1963,Z1963⟩,Z3472,(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5016,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5692 u100 100) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2035,(R Z7216 u75 75),Z2035,Z2035⟩,Z3663⟩,⟨⟨(R Z296 u69 69),(R Z5312 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1161 71),(R Z5862 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R Z7589 u28 28),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,(R Z4363 u91 91)⟩,⟨⟨Z473,(R Z5429 u91 91),Z473,Z473⟩,⟨(R u84 Z1434 84),Z6462,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2848 u53 53),Z4773⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5550 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1736,Z6900,Z1736,Z1736⟩,(R u126 Z3302 126),Z4861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5050 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z5730,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2077 u100 100),(R (R Z7270 u75 75) u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3825⟩,⟨⟨(R u71 Z321 71),Z5347,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),Z5998,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2563,(R Z7703 u116 116),Z2563,Z2563⟩,Z4463⟩,⟨⟨(R Z515 u43 43),(R (R Z5452 u91 91) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6610,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4794⟩,⟨⟨Z770,(R (R Z5597 u100 100) u127 127),Z770,Z770⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6965,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,Z3357,Z4892⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5221 u91 91) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),Z5774,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7357 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z4067⟩,⟨⟨(R u7 Z344 7),Z5376,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,(R Z6110 u80 80),Z1232,Z1232⟩,⟨(R (R Z2638 u35 35) u179 179),Z7790,(R (R Z2638 u35 35) u179 179),(R (R Z2638 u35 35) u179 179)⟩,Z4639⟩,⟨⟨Z609,(R Z5482 u91 91),Z609,Z609⟩,⟨(R Z1603 u127 127),(R Z6769 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z2947 57),Z4813⟩,⟨⟨(R u65 Z847 65),(R Z5631 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7026,Z1924,Z1924⟩,Z3425,Z4946⟩⟩,⟨⟨⟨Z247,Z5261,Z247,Z247⟩,⟨(R Z1123 u94 94),Z5830,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125)⟩,Z4235⟩,⟨⟨(R u65 Z421 65),Z5405,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6310 u28 28) u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2689 u20 20),(R Z4731 u127 127)⟩,⟨⟨(R Z649 u69 69),(R (R Z5508 u91 91) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1659,Z6855,Z1659,Z1659⟩,(R Z3043 u43 43),Z4836⟩,⟨⟨(R u84 Z894 84),(R Z5653 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7134 u28 28) u111 111),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3500,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5029,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R (R Z5697 u100 100) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2044,(R Z7226 u75 75),Z2044,Z2044⟩,Z3691⟩,⟨⟨(R u7 Z305 7),(R Z5319 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5872 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2516 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4383⟩,⟨⟨Z480,(R Z5435 u91 91),Z480,Z480⟩,⟨(R u84 Z1440 84),(R Z6522 u111 111),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u117 Z2854 117),Z4778⟩,⟨⟨(R u7 Z710 7),Z5570,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6921,Z1755,Z1755⟩,(R u126 Z3306 126),Z4866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5197,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5740,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2081 u100 100),(R (R Z7297 u28 28) u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3868⟩,⟨⟨(R u71 Z332 71),(R Z5356 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R Z6022 u116 116),Z1212,Z1212⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7742 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4505 u100 100)⟩,⟨⟨Z547,(R Z5459 u91 91),Z547,Z547⟩,⟨Z1554,(R Z6682 u116 116),Z1554,Z1554⟩,Z2914,(R Z4799 u91 91)⟩,⟨⟨Z777,(R Z5607 u127 127),Z777,Z777⟩,⟨Z1834,(R Z6980 u116 116),Z1834,Z1834⟩,Z3375,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5234 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,Z5780,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7389 u111 111),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z4091⟩,⟨⟨(R u71 Z366 71),(R Z5381 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z6130 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2661 u116 116) u123 123),Z4651⟩,⟨⟨Z626,(R Z5488 u91 91),Z626,Z626⟩,⟨Z1614,(R Z6788 u80 80),Z1614,Z1614⟩,(R u121 Z2962 121),Z4820⟩,⟨⟨(R u65 Z854 65),Z5636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z7051 u75 75) u116 116),Z1937,Z1937⟩,Z3441,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z270,Z5266,Z270,Z270⟩,⟨(R (R Z1128 u94 94) u118 118),Z5841,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2404,(R Z7463 u80 80),Z2404,Z2404⟩,Z4259⟩,⟨⟨Z450,Z5410,Z450,Z450⟩,⟨Z1328,(R (R Z6342 u80 80) u116 116),Z1328,Z1328⟩,(R u117 Z2761 117),Z4738⟩,⟨⟨Z653,Z5514,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z6886 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z4842 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5661 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1986 7),(R Z7143 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3506,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5036,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z5705 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2055,(R Z7242 u75 75),Z2055,Z2055⟩,Z3754⟩,⟨⟨(R u7 Z309 7),(R Z5325 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5966,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2541 121),(R Z7641 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4415⟩,⟨⟨Z486,(R Z5441 u91 91),Z486,Z486⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6546 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2876 u127 127),Z4785⟩,⟨⟨(R u7 Z720 7),Z5579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),Z6927,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3322,Z4881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5750,Z1044,Z1044⟩,⟨Z2145,(R Z7333 u28 28),Z2145,Z2145⟩,Z4023⟩,⟨⟨(R u7 Z336 7),(R Z5361 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),Z6054,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7754 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4543⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z5465 u91 91),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1566,Z6713,Z1566,Z1566⟩,(R (R Z2927 u116 116) u118 118),(R Z4803 u91 91)⟩,⟨⟨Z783,Z5612,Z783,Z783⟩,⟨Z1893,(R (R Z6998 u28 28) u111 111),Z1893,Z1893⟩,Z3384,Z4921⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5244,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5787 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u108 Z2287 108),(R (R Z7413 u28 28) u80 80),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z4111⟩,⟨⟨Z387,Z5394,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z6194 u28 28) u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2671,(R Z4671 u127 127)⟩,⟨⟨Z632,(R Z5494 u91 91),Z632,Z632⟩,⟨Z1637,(R Z6840 u28 28),Z1637,Z1637⟩,(R u126 (R u121 Z2997 121) 126),(R Z4825 u127 127)⟩,⟨⟨Z869,Z5641,Z869,Z869⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7073 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3449,(R Z4955 u91 91)⟩⟩,⟨⟨⟨Z288,(R Z5276 u127 127),Z288,Z288⟩,⟨(R u7 Z1137 7),Z5850,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2423 u43 43),(R Z7520 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4307⟩,⟨⟨Z459,(R Z5417 u127 127),Z459,Z459⟩,⟨(R Z1340 u94 94),Z6370,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4746⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5521 u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,(R u126 Z3200 126),(R Z4847 u100 100)⟩,⟨⟨(R u84 Z905 84),(R Z5669 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),(R Z7165 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3545,(R Z4990 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5010,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R (R Z5686 u100 100) u127 127),Z910,Z910⟩,⟨(R u71 Z2019 71),(R (R Z7197 u75 75) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3613⟩,⟨⟨Z293,Z5301,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5856 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7568 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4339 u91 91)⟩,⟨⟨Z467,(R Z5424 u91 91),Z467,Z467⟩,⟨(R (R Z1366 u28 28) u155 155),Z6418,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,Z2833,(R Z4769 u91 91)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5531 u100 100) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1729,Z6896,Z1729,Z1729⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z4856⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5045,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5714,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2071,(R (R (R Z7255 u28 28) u75 75) u116 116),Z2071,Z2071⟩,Z3800⟩,⟨⟨(R u7 Z316 7),Z5342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,Z5986,Z1197,Z1197⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7695 u28 28) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4443⟩,⟨⟨Z491,(R (R Z5448 u91 91) u100 100),Z491,Z491⟩,⟨Z1487,Z6570,Z1487,Z1487⟩,Z2897,Z4791⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u111 111),(R Z5592 u100 100),(R (R (R Z754 u75 75) u80 80) u111 111),(R (R (R Z754 u75 75) u80 80) u111 111)⟩,⟨(R Z1764 u100 100),(R Z6937 u80 80),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3352,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5212 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5768,Z1054,Z1054⟩,⟨(R u108 Z2177 108),(R Z7350 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z4055⟩,⟨⟨(R u7 Z341 7),(R Z5372 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z6090 u111 111),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2626,(R Z7774 u116 116),Z2626,Z2626⟩,(R Z4587 u127 127)⟩,⟨⟨(R u108 Z592 108),(R Z5471 u91 91),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1600 u91 91),(R (R Z6754 u28 28) u75 75),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u57 Z2941 57),(R Z4810 u91 91)⟩,⟨⟨(R u65 Z840 65),Z5626,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),Z7004,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3413,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5256 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5823,Z1105,Z1105⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7447 u28 28) u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4211⟩,⟨⟨(R u1 Z398 1),Z5400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6254 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2680,(R Z4707 u127 127)⟩,⟨⟨Z644,(R (R Z5502 u91 91) u127 127),Z644,Z644⟩,⟨(R (R Z1655 u80 80) u94 94),Z6848,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u57 Z3029 57),Z4832⟩,⟨⟨(R Z888 u20 20),Z5650,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7109,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3489,(R (R Z4965 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5018,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z5693 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2038,(R (R Z7217 u28 28) u75 75),Z2038,Z2038⟩,Z3670⟩,⟨⟨(R Z297 u69 69),(R (R Z5315 u91 91) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1163 71),Z5866,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨Z476,(R (R Z5431 u91 91) u100 100),Z476,Z476⟩,⟨(R u84 Z1435 84),(R Z6494 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2849 u53 53),Z4774⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5563,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1743,(R Z6911 u75 75),Z1743,Z1743⟩,(R u126 Z3303 126),Z4862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5054,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5732,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2078 u100 100),(R (R Z7285 u75 75) u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3850⟩,⟨⟨(R u71 Z322 71),Z5349,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),Z6006,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2576,(R Z7733 u28 28),Z2576,Z2576⟩,(R Z4467 u127 127)⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5453 u91 91) u100 100) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6618 u111 111),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4796⟩,⟨⟨Z771,Z5598,Z771,Z771⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z6972 u28 28),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,Z3359,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5222,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z5776,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7362,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z4071⟩,⟨⟨(R u71 Z361 71),Z5377,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨(R u99 Z2651 99),(R (R Z7794 u111 111) u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4643⟩,⟨⟨Z621,(R Z5485 u91 91),Z621,Z621⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z6783 u28 28) u80 80),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4814 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5632,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z7029 u116 116),Z1925,Z1925⟩,Z3427,Z4947⟩⟩,⟨⟨⟨Z267,Z5262,Z267,Z267⟩,⟨(R (R Z1124 u94 94) u118 118),Z5835,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R Z7452 u28 28) u80 80),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125)⟩,Z4243⟩,⟨⟨(R u65 Z430 65),Z5406,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z6318 u80 80),Z1316,Z1316⟩,(R Z2692 u20 20),Z4734⟩,⟨⟨(R Z650 u69 69),(R Z5509 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),(R Z6876 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3071,(R Z4837 u127 127)⟩,⟨⟨Z895,(R Z5655 u100 100),Z895,Z895⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7135 u28 28) u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3501,(R Z4978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z5699 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2047,(R Z7227 u75 75),Z2047,Z2047⟩,Z3692⟩,⟨⟨(R u7 Z306 7),(R Z5320 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5954,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2530 u53 53),(R Z7596 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z4391⟩,⟨⟨Z483,(R Z5436 u91 91),Z483,Z483⟩,⟨(R Z1443 u91 91),(R Z6526 u116 116),(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R u117 Z2855 117),Z4782⟩,⟨⟨(R u7 Z713 7),(R Z5571 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,(R Z6922 u28 28),Z1756,Z1756⟩,(R Z3315 u127 127),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5198,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5741,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2082 u100 100),(R Z7298 u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3999⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5357 u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1213 84),Z6026,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7743 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4511 u100 100) u127 127)⟩,⟨⟨Z548,(R Z5461 u91 91),Z548,Z548⟩,⟨Z1557,Z6686,Z1557,Z1557⟩,Z2924,(R Z4800 u91 91)⟩,⟨⟨Z778,Z5609,Z778,Z778⟩,⟨Z1837,(R Z6990 u116 116),Z1837,Z1837⟩,Z3376,Z4901⟩⟩,⟨⟨⟨Z163,(R Z5235 u100 100),Z163,Z163⟩,⟨Z1079,Z5781,Z1079,Z1079⟩,⟨(R u108 Z2280 108),(R Z7390 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z4095⟩,⟨⟨(R u71 Z367 71),Z5390,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z6138,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2667,Z4655⟩,⟨⟨Z628,(R Z5491 u91 91),Z628,Z628⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6791 u80 80) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),Z4821⟩,⟨⟨(R u65 Z856 65),(R Z5637 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7058 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3443,(R Z4952 u91 91)⟩⟩,⟨⟨⟨Z284,(R Z5267 u127 127),Z284,Z284⟩,⟨Z1129,(R Z5842 u127 127),Z1129,Z1129⟩,⟨Z2409,(R (R Z7481 u80 80) u116 116),Z2409,Z2409⟩,Z4263⟩,⟨⟨Z452,(R Z5411 u127 127),Z452,Z452⟩,⟨(R Z1336 u94 94),Z6354,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u117 Z2764 117),(R Z4739 u100 100)⟩,⟨⟨Z654,Z5515,Z654,Z654⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6887,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z4843 u100 100)⟩,⟨⟨(R u84 Z902 84),(R (R Z5662 u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1987 7),(R Z7150 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3517,Z4985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5039,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5706 u100 100) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2058,(R Z7243 u75 75),Z2058,Z2058⟩,Z3756⟩,⟨⟨(R u7 Z310 7),(R (R Z5326 u91 91) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5970 u80 80),Z1182,Z1182⟩,⟨(R u121 Z2542 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4419 u127 127)⟩,⟨⟨Z487,(R (R Z5442 u91 91) u127 127),Z487,Z487⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6550 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2878,Z4786⟩,⟨⟨(R u7 Z722 7),(R Z5580 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R Z6929 u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3323,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5208 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R Z5751 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7335,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z4031⟩,⟨⟨(R u7 Z337 7),(R (R Z5362 u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z6058,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2611 u118 118),(R (R Z7760 u28 28) u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4547⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z5466 u91 91),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1571,(R Z6738 u28 28),Z1571,Z1571⟩,(R Z2928 u118 118),(R Z4805 u91 91)⟩,⟨⟨(R u1 Z814 1),Z5614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),(R (R Z6999 u28 28) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3385,Z4927⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5245,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5788 u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7425 u80 80),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z4113⟩,⟨⟨(R u1 Z389 1),Z5395,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z6202 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2672,Z4687⟩,⟨⟨Z635,(R Z5496 u91 91),Z635,Z635⟩,⟨Z1639,(R Z6843 u28 28),Z1639,Z1639⟩,(R u126 (R u121 Z2998 121) 126),(R Z4826 u100 100)⟩,⟨⟨Z873,(R Z5642 u127 127),Z873,Z873⟩,⟨Z1951,(R Z7074 u80 80),Z1951,Z1951⟩,Z3469,(R Z4956 u91 91)⟩⟩,⟨⟨⟨Z289,Z5285,Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z5851 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2427 u43 43),(R Z7522 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,(R Z4311 u127 127)⟩,⟨⟨Z460,(R (R Z5419 u91 91) u100 100),Z460,Z460⟩,⟨Z1358,Z6382,Z1358,Z1358⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4748⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5525 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1717,(R Z6891 u28 28),Z1717,Z1717⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u84 Z906 84),(R Z5670 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2007 71),(R Z7176 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3546,(R Z4996 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25310 ok25310)
