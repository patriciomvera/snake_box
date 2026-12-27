import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s38815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 101166075904032) (lf 90117)) (node (lf 6778363941) (lf 7379472334386467536924) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039095364) (lf 1144019866924957760) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407143297191) (lf 7231871349203642138632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 109960827576454) (lf 954848891969896476) (lf 7674737337554715590692) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 954857684640038952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 8486529217773582450784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 6272568601973985820684) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 999907981276201030) (lf 1812127763)) (node (lf 105015642841255) (lf 7379517379178834346028) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288983) (lf 134705073340448) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 7305586274501646270484) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875818004) (lf 1035944471588290644) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115490054320) (lf 8412616117599299239990) (lf 106115490054320) (lf 106115490054320)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 882787994900365334) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3424627) (lf 936845484885409824) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 7379562406379015110684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 8486511190180933402696) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 8781442887394336833544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 1116978477548142603) (lf 972878685722574886) (lf 95118293049477)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1144040757645885542) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 765688905285763084) (lf 8523800663) (lf 8523800663))) (node (node (lf 5704491029) (lf 100064618528822) (lf 7969885260326791331908) (lf 5704491029)) (node (lf 16644513974) (lf 9150449846254446313516) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 1103490771497566246) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 792714901499150356) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 126453166162006) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1116992771199778870) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764496) (lf 7969660047360073564168) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 6494019608349008805910) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 999907975236206624) (lf 2483200005)) (node (lf 1333091880732508168) (lf 9371846795140289593372) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436383245) (lf 1035944469373567060) (lf 5436383245) (lf 5436383245)) (node (lf 69826438324327) (lf 8781532959386884407304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 5771689995) (lf 7969786166841337839658) (lf 1302667)) (node (lf 11215841098488869093392) (lf 109958276907048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785989) (lf 1103492968507588616) (lf 121510330785989) (lf 121510330785989)) (node (lf 25233924184) (lf 7969732107153134878732) (lf 25233924184) (lf 25233924184))) (node (node (lf 5838921751) (lf 1008911876090232843) (lf 5838921751) (lf 5838921751)) (node (lf 8523358271) (lf 9371900847131911159852) (lf 8523358271) (lf 8523358271)) (node (lf 120960373571738) (lf 134702926594110) (lf 120960373571738) (lf 120960373571738)) (node (lf 3375389) (lf 8781388850795878055956) (lf 3375389) (lf 3375389))) (node (node (lf 4362346527) (lf 1035953265466703883) (lf 4362346527) (lf 4362346527)) (node (lf 954873085387358340) (lf 8265042170506912530496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 55531981545509) (lf 693629111553441800) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391821) (lf 7674728322658879438870) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 126452897726475) (lf 7010555471708161441828) (lf 319495)) (node (lf 59926403964965) (lf 1008892085552283676) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 1144030862041235540) (lf 7449731143) (lf 7449731143)) (node (lf 1958097) (lf 6051198665889813790732) (lf 1958097) (lf 1958097))) (node (node (lf 3288473609) (lf 819749699509993516) (lf 7969930285327948841008) (lf 3288473609)) (node (lf 20669825044) (lf 1026943867054456872) (lf 20669825044) (lf 20669825044)) (node (lf 52232641470487) (lf 1103475377126588436) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826438225983) (lf 882806691430170636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959253) (lf 1026930672914726919) (lf 5972959253) (lf 5972959253)) (node (lf 1144019871287591070) (lf 1035922479409578028) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690001999) (lf 1103500669518282826) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408169) (lf 7305793440084505690132) (lf 3408169) (lf 3408169))) (node (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 105560230510656) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808136231) (lf 1071931485487104008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 891797393312579610) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 792724797103849504) (lf 286731)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 8412670170690432434248) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 7969741112153366380552) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 85767678558219) (lf 7969903257133114802212) (lf 221195)) (node (lf 8707709976289488437388) (lf 1035922479140667432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1035951066711900256) (lf 15101206729) (lf 15101206729)) (node (lf 1859763) (lf 7969669056758351577100) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 94565113888779) (lf 999917876880851032) (lf 10403094675)) (node (lf 135802505322663) (lf 8412535047308448284716) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 134702523777060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 6051225691885624573972) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1117009264881107028) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 9371846809433940754486) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 5534689829625983565832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 999881586956828694) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3375481) (lf 108863999754272) (lf 1597579)) (node (lf 127005875298467) (lf 8412580074508629049372) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270217) (lf 8486529204579442917448) (lf 14564270217) (lf 14564270217)) (node (lf 13355929156955920744490) (lf 936849886690279432) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 774704907479523466) (lf 1144000076588236828) (lf 7305793449980110340134) (lf 774704907479523466)) (node (lf 11745452199) (lf 105558888153128) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 1103463281693196296) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882782497342226444) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 1026920779659116598) (lf 8191327254005001420868) (lf 117108525670533)) (node (lf 21072691242) (lf 8265042159511796252716) (lf 21072691242) (lf 21072691242)) (node (lf 136354476007636) (lf 1103503965637296166) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 891794094777696276) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 139647037456470) (lf 6375612447) (lf 6375612447)) (node (lf 5704851525) (lf 9150593966940080570422) (lf 5704851525) (lf 5704851525)) (node (lf 123709823844560) (lf 675614713043927048) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522881) (lf 7305703369191469744150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 828753601907441700) (lf 10000343173)) (node (lf 7181033515) (lf 8486457122796149047324) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285802479628) (lf 8412724220483030745172) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13503584176538181550126) (lf 8191246156226359771144) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433735) (lf 125351036780555) (lf 7674755355251759988778) (lf 1433735)) (node (lf 11879702701) (lf 1008922871206674472) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1103512759717183496) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 7674593209172499939340) (lf 16711884985) (lf 16711884985))) (node (node (lf 819742003734659206) (lf 105562176831552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 94565114232876) (lf 8523341879) (lf 8523341879)) (node (lf 794717) (lf 134704134553680) (lf 794717) (lf 794717)) (node (lf 3178785) (lf 7674593213570546450452) (lf 3178785) (lf 3178785))) (node (node (lf 6509830161) (lf 1117018061242564708) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276696404100) (lf 9150485886046581620800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13134568224772871192612) (lf 7674539163777948139528) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178833) (lf 7674737329858134196246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 85764591550475) (lf 7969786163542802956324) (lf 1368199)) (node (lf 11068532859376786292772) (lf 1026906484061798428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966989007) (lf 123152416637014) (lf 14966989007) (lf 14966989007)) (node (lf 1941681) (lf 828743704692031500) (lf 1941681) (lf 1941681))) (node (node (lf 5436219409) (lf 900814492802809900) (lf 891817192172601406) (lf 5436219409)) (node (lf 65424633159703) (lf 1144037459110920232) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1103500665894404116) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884026638398) (lf 7969849200743446724620) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261056276323024904) (lf 1035937874518523976) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356162593) (lf 1144008871808679980) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 1103503968992739416) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326251) (lf 7969885233938512265236) (lf 3326251) (lf 3326251))) (node (node (lf 12013887651) (lf 864776894657396764) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400238163494748198) (lf 828752500516749320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375457) (lf 6272640667264605274138) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 936839987327189024) (lf 548899)) (node (lf 125355399856260) (lf 7379517370382741323804) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270279) (lf 9371900862525073948744) (lf 14564270279) (lf 14564270279)) (node (lf 2040037) (lf 7453250292487068925960) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 828759099599880230) (lf 1269899)) (node (lf 4228259887) (lf 864791188308672552) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 1144037459111002208) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 828747003226963980) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 7969876249829001691198) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9371765739143089799212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1103496268921569316) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 7010456383720266088468) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 1144030862913814612) (lf 103914386137229) (lf 103914386137229)) (node (lf 13356277955) (lf 8486457137089800208438) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 6124985639985762959368) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 828752501456273430) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 130854232637472) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 9371810766343270563868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198019) (lf 1035937872572366920) (lf 13893198019) (lf 13893198019)) (node (lf 7315742765) (lf 7305766411889671651336) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 100064618266664) (lf 7969885243834116915238) (lf 385035)) (node (lf 16040452263) (lf 105560230330408) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1103472077786349576) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 6125057699778824273932) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558232961156) (lf 100064887128118) (lf 8781587036667273412678) (lf 116558232961156)) (node (lf 12953559213) (lf 9150485875051465343020) (lf 12953559213) (lf 12953559213)) (node (lf 14967087315) (lf 1103486374122078256) (lf 14967087315) (lf 14967087315)) (node (lf 3227927) (lf 6125057704176870785044) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 5704818693) (lf 9371972910223507357750) (lf 5704818693) (lf 5704818693)) (node (lf 7181492323) (lf 828744803935240200) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 855785094336987158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 6494019616045590200356) (lf 11074117765)) (node (lf 95669055742090) (lf 1008892084881113116) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465227) (lf 9371954912317672259668) (lf 5436465227) (lf 5436465227)) (node (lf 17114718415) (lf 7969930263337716285448) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695919) (lf 9060565032) (lf 855785096081817648) (lf 1695919)) (node (lf 11879686289) (lf 1117009263874179112) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1103478675124649996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 819742003734659206) (lf 1144019867529101376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 8486511174787770613804) (lf 140200686117047) (lf 140200686117047)) (node (lf 761885) (lf 1103490773510832196) (lf 761885) (lf 761885)) (node (lf 3195173) (lf 828759098391920660) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676933) (lf 792708304429383688) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 8191327228716233981974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2751602697) (lf 774704907143184412) (lf 936849888569327652) (lf 2751602697)) (node (lf 95119232770189) (lf 9150620974244193681436) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 125351439925334) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 94567060389932) (lf 891820490707484740) (lf 11879456905)) (node (lf 105015777091763) (lf 1144039658134208552) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215052822) (lf 134702523662358) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773386943) (lf 675621310113693716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671595675) (lf 1117002668079775816) (lf 10671595675) (lf 10671595675)) (node (lf 106115691421881) (lf 8412580088802280210486) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 5682227753418909384712) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 8781623037976501747732) (lf 3457325) (lf 3457325))) (node (node (lf 2751766563) (lf 1008892084880736284) (lf 2751766563) (lf 2751766563)) (node (lf 40136939708425) (lf 8486529200181396406336) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 7453223270889304653832) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7231889373497756303386) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 909820588183601184) (lf 1204357)) (node (lf 30239321546787) (lf 8412535038512355262492) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399365) (lf 109958277021768) (lf 14027399365) (lf 14027399365)) (node (lf 136354878750920) (lf 7305703361494888349704) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 3020136461) (lf 1035913683047514123) (lf 882806693175001126) (lf 3020136461)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1117018059967381604) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 864791193073483830) (lf 7969930293024530235454) (lf 1220629)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967257) (lf 1103478676869480486) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 7969687075554907602964) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 125351037157387) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624729795) (lf 1008906378532274230) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 7231790284410349322248) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473723) (lf 7231871356900223533078) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 972885277557686304) (lf 4630585349)) (node (lf 26940786663433) (lf 8412616103305648078876) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432397) (lf 1144024264971468872) (lf 5436432397) (lf 5436432397)) (node (lf 1941733) (lf 7453367386077380771848) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 109960223064104) (lf 8191327237512327004198) (lf 1187975)) (node (lf 35737416605737) (lf 109956934729768) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200348022960848916) (lf 134702523547656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 900825483422728203) (lf 8781623070961850581072) (lf 3691175955)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 14966939803) (lf 1103496269726875696) (lf 14966939803) (lf 14966939803)) (node (lf 3490073) (lf 7305649324896429572116) (lf 3490073) (lf 3490073))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1116992771199942710) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 972878684648833046) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 9060024331) (lf 7674611236765148987428) (lf 13221798021)) (node (lf 26941055131685) (lf 1116978477548617756) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9371972926716181774420) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 8781650052977196253192) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731789) (lf 136348770959400) (lf 7969849220534656024624) (lf 2214731789)) (node (lf 12282388627) (lf 126450683002920) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1103464382010146836) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 7010555458514021908492) (lf 1941693) (lf 1941693))) (node (node (lf 2214780937) (lf 109960223178824) (lf 2214780937) (lf 2214780937)) (node (lf 140200551833759) (lf 8486529189186280128556) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 1103512763743715396) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 882806691967041556) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 136347495776267) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 9371900858127027437632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 891787497707929608) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 765696601867157530) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 864776894657298443) (lf 7969849213937586257956) (lf 79174032212100)) (node (lf 130304007577741) (lf 9372062967922403770396) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1117019159478976598) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1008900880973791243) (lf 999906881764573252) (lf 1204243)) (node (lf 105015777091735) (lf 136347495776296) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 16443179040) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203706269886) (lf 6493929535256949604372) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888236565) (lf 1008922873824018516) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305118384) (lf 9371810780636921724982) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862815) (lf 6272523563778688778248) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 738672804677025814) (lf 3211569) (lf 3211569))) (node (node (lf 55528357437477) (lf 1116978477548240924) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1035933474525855808) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 8781388844198808289288) (lf 16577781927) (lf 16577781927)) (node (lf 3424613) (lf 8781415875692177211418) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 891802890870751264) (lf 286725)) (node (lf 6778298373) (lf 7822194192156302082076) (lf 6778298373) (lf 6778298373)) (node (lf 12101460469257547055112) (lf 9372062987713613070400) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 109960827576452) (lf 954848888546885643) (lf 7969885242734605287460) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 94563771711528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 1026943867457142880) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023635) (lf 6493929530858903093260) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 1035922481355735084) (lf 1071965575314260038) (lf 5570224147)) (node (lf 105015642841239) (lf 7822239236948668891180) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 1103473179177041956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875817996) (lf 1035944469373550603) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1597507) (lf 8486403093894271664182) (lf 1597507) (lf 1597507)) (node (lf 53332690051161) (lf 7674476113383164837896) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424565) (lf 891795194289324054) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3506547) (lf 972874282441244704) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7822284264148849655836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1008916274808094792) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 1116978478823964700) (lf 999900283486847014) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1144014369366392872) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 9372063008604333998182) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 792710503452639244) (lf 8523800631) (lf 8523800631))) (node (node (lf 696341) (lf 100064886964278) (lf 8191246189211708604484) (lf 696341)) (node (lf 136352328261814) (lf 9371810775139363586092) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 1103492970520854566) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 101165002129428) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 9329000534) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1144014369366655030) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 8191020976244990836744) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408193) (lf 828755799991205910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 972891874627551264) (lf 4630683653)) (node (lf 1333091880732491784) (lf 954848888681562140) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6241787917) (lf 116555346788436) (lf 6241787917) (lf 6241787917)) (node (lf 61030076833871) (lf 7453376393276635529224) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 123154362794024) (lf 855785095679164458) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1117002666804314152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 1103496267042521096) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 8781388846397831544844) (lf 16712130777) (lf 16712130777))) (node (node (lf 47832446984211) (lf 1026926277217255488) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956087) (lf 1008900880974135340) (lf 69823350956087) (lf 69823350956087)) (node (lf 122059885199514) (lf 134703329247300) (lf 122059885199514) (lf 122059885199514)) (node (lf 3440925) (lf 828753600833699860) (lf 3440925) (lf 3440925))) (node (node (lf 4362346525) (lf 125351439925259) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 8412616123096857378880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603340847750594628) (lf 6272586614173472079880) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3440973) (lf 7969876227838769135638) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 136348502523915) (lf 7305703376888051138596) (lf 581639)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9372062998708729348180) (lf 7449862223) (lf 7449862223)) (node (lf 1958065) (lf 6124985642184786214924) (lf 1958065) (lf 1958065))) (node (node (lf 5435957257) (lf 864785690750451723) (lf 8191327243009885143088) (lf 5435957257)) (node (lf 20669825044) (lf 1035951066443415592) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 1103478675661520916) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640414) (lf 891813890684928012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972860937) (lf 1026930675263766600) (lf 5972860937) (lf 5972860937)) (node (lf 9371810785588483047582) (lf 9150620983040286703660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701911) (lf 1103500669920936016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424553) (lf 7674728321559367811092) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1116998268757917760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 65427854647335) (lf 6125057697579801018376) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277151) (lf 936833390257373210) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 101166210138144) (lf 548875)) (node (lf 94569074278532) (lf 774704904928591900) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 8486457146985404858440) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040039) (lf 6494019600652427411464) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 85771235803164) (lf 7969930278730879074340) (lf 352267)) (node (lf 1433647) (lf 94565113888808) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 9150621011627589025888) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 94567328989228) (lf 1071975470918910040) (lf 12013707411)) (node (lf 135801968320663) (lf 8486322023603420708908) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 1103486373316771876) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 6125012668180596998164) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1117009263874179083) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 954863182332723254) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 5682263782215928414216) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 6125057705276382412822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3408249) (lf 114361557975072) (lf 1335443)) (node (lf 819750800901554310) (lf 8486367050803601473564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7969930299079227113608) (lf 1026930673317609544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 972878683709308936) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 94567060045864) (lf 7674728331454972461094) (lf 774704907278172292)) (node (lf 12819226795) (lf 1008911876090232872) (lf 12819226795) (lf 12819226795)) (node (lf 51132995624981) (lf 1103464381204840456) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114800375) (lf 891789696731185164) (lf 17114800375) (lf 17114800375))) (node (node (lf 85771907383428) (lf 1035927978913873974) (lf 8781623064364780814404) (lf 85771907383428)) (node (lf 21072691226) (lf 8412616112101741101100) (lf 21072691226) (lf 21072691226)) (node (lf 136354006204616) (lf 1103478677137915946) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 936830091722489876) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 139647305891926) (lf 2080595991) (lf 2080595991)) (node (lf 6778593349) (lf 8486529194683838267446) (lf 6778593349) (lf 6778593349)) (node (lf 1859683) (lf 6051207670890045292552) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7674638250666331865110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 954848890023739420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285399777292) (lf 8486511196778003169364) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 17114718439) (lf 8781541966586139164680) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695879) (lf 125353654517800) (lf 8191264189316566958122) (lf 1695879)) (node (lf 12953460911) (lf 1026937269984591912) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 1103463281961631756) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 828755799320117260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 86871553228934) (lf 86871553228934)) (node (lf 8523341871) (lf 1116987273641639980) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 134704671424600) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 7969741118750436147220) (lf 3211553) (lf 3211553))) (node (node (lf 6510092321) (lf 1144039658738401380) (lf 6510092321) (lf 6510092321)) (node (lf 47833655337027) (lf 9371846814931498893376) (lf 47833655337027) (lf 47833655337027)) (node (lf 1603340847750348836) (lf 7969687068957837836296) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 7969885235038023893014) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 85771235426332) (lf 855785095276511268) (lf 1630343)) (node (lf 11068532857727317475340) (lf 9150611967044938924060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730831) (lf 1117015860944044118) (lf 16040730831) (lf 16040730831)) (node (lf 15906513073) (lf 7010429357724455305228) (lf 15906513073) (lf 15906513073))) (node (node (lf 9731940489) (lf 954857688062918700) (lf 936853188446388286) (lf 9731940489)) (node (lf 1396180759832092710) (lf 1035953265466703912) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 103367511432038939215151174) (lf 134700240994326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388959) (lf 7969885229540465754124) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1261056276323008520) (lf 1035937872303685643) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926223028272) (lf 9372062976718496792620) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 1103512765085892696) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375405) (lf 8191246162823429537812) (lf 3375405) (lf 3375405))) (node (node (lf 15235113123) (lf 900805692213231644) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1008911876761583680) (lf 1646665) (lf 1646665)) (node (lf 16040911075) (lf 7010501413119470108680) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 828753601236353050) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 972868784883023904) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 1008916274136924232) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876169) (lf 7969759126551875895304) (lf 1876169) (lf 1876169))) (node (node (lf 1400971) (lf 1026906486007955484) (lf 7305703377987562766374) (lf 1400971)) (node (lf 7449485359) (lf 900819985864507432) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7010456379322219577356) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1144008872412823596) (lf 7674737351848366751806) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7379562415175108132908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 7231817312605183361044) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 123154362794070) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 954863183674900534) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600452128) (lf 6493920521460625080328) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3506553) (lf 972881979022753824) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7822320292945868685340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263322349706) (lf 9150620998433449492552) (lf 113263322349706) (lf 113263322349706)) (node (lf 893029) (lf 7674701293364533772296) (lf 893029) (lf 893029))) (node (node (lf 647179) (lf 105557411561479) (lf 8191246172719034187814) (lf 647179)) (node (lf 16040583343) (lf 1116998268757737512) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731908) (lf 1103473177297993736) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114783927) (lf 6272631652368769122316) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 1116992772206690358) (lf 8191327255104513048646) (lf 954848892909928580)) (node (lf 12953559197) (lf 9371846803936382615596) (lf 12953559197) (lf 12953559197)) (node (lf 14967087259) (lf 1103489672657010736) (lf 14967087259) (lf 14967087259)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1035951066443415563) (lf 6375858207) (lf 6375858207)) (node (lf 6778560517) (lf 1035927976967716918) (lf 6778560517) (lf 6778560517)) (node (lf 106993846205060452603936802) (lf 7010438362724686807048) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3342663) (lf 882806692101259286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 828755800930730020) (lf 13221601413)) (node (lf 94569476931722) (lf 1026906483659030556) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 17114718383) (lf 8191291192222633558024) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574581133446) (lf 9329000488) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1144030862041055272) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 134702523580428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 7674611223571009454092) (lf 2007261) (lf 2007261))) (node (node (lf 2214780949) (lf 1144019866924613643) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117039) (lf 1008900881645305900) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 1103492972534120516) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 7674638249566820237332) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 101164196823048) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 8781650060673777647638) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 819740903148535836) (lf 972878685588357156) (lf 4899086345)) (node (lf 103915728511141) (lf 9371981903129110954012) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1117018059967332438) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 94563771711499) (lf 909834889216999492) (lf 14026940553)) (node (lf 101717107957927) (lf 126450951569448) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1103489670912180246) (lf 1777753) (lf 1777753)) (node (lf 140204243271902) (lf 6051207677487115059220) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537361555) (lf 1144024265575612488) (lf 10537361555) (lf 10537361555)) (node (lf 106115691421873) (lf 8486367065097252634678) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114603743) (lf 630578716770140168) (lf 17114603743) (lf 17114603743)) (node (lf 3506477) (lf 693636808134836246) (lf 3506477) (lf 3506477))) (node (node (lf 3020202019) (lf 1026906483658653724) (lf 3020202019) (lf 3020202019)) (node (lf 48933703852103) (lf 1026926275271098432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 7305676349792728727578) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 101166881308704) (lf 1335429)) (node (lf 56627600613411) (lf 8486322014807327686684) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455598217) (lf 1117002666804428872) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084331) (lf 7453277314084833198088) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 80999653353768227677749252) (lf 85769020735495) (lf 891813892429758502) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1026920777309929512) (lf 4228243495) (lf 4228243495)) (node (lf 12470386349580669698066) (lf 1144039658134257764) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 172051) (lf 900819990092513334) (lf 8191327250706466537534) (lf 172051)) (node (lf 12886417590) (lf 8412580083304722071596) (lf 12886417590) (lf 12886417590)) (node (lf 8120901705) (lf 134702523793446) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 738671705165398036) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 125353654517846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161600707) (lf 1026920777310191670) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 7305577260705321746440) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506491) (lf 7305658333195195957270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 999906875724562464) (lf 1409392645)) (node (lf 26940786647049) (lf 8486403079600620503068) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241738821) (lf 9372062992111659581512) (lf 6241738821) (lf 6241738821)) (node (lf 1941677) (lf 7674728314962298044424) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 116557292929064) (lf 828759099868315690) (lf 1302673)) (node (lf 26941055115281) (lf 1008916274136809512) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544200349672429617172) (lf 1103486371437723656) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 7305649320498383061004) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5838659603) (lf 954868683179196480) (lf 5838659603) (lf 5838659603)) (node (lf 4362592311) (lf 8486457131592242069548) (lf 4362592311) (lf 4362592311)) (node (lf 122060556353738) (lf 1103500667773452336) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195163) (lf 7453223277486374420500) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 1117015860944044043) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 9372062982216054931510) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 999900282413105174) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 100064618266635) (lf 7969759141945038684196) (lf 1105927)) (node (lf 26941055131661) (lf 1144000075715493916) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 1958125) (lf 5534689831825006821388) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 139647037456424) (lf 7969876242132420296752) (lf 3288473613)) (node (lf 100067571941522) (lf 7114244136) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232775720983) (lf 134700106776596) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 7305703363693911605260) (lf 1810621) (lf 1810621))) (node (node (lf 5972959255) (lf 109960491614280) (lf 5972959255) (lf 5972959255)) (node (lf 864796144030826654) (lf 1026915280154820652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 1103496271203270726) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 891813891221798932) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 136348770959466) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1008911876090413120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 936823494652723208) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 101165404782618) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900799099506311300) (lf 900805696441352220) (lf 7305793448880598712356) (lf 900799099506311300)) (node (lf 103915460010125) (lf 819749693805658152) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 1144040757645852758) (lf 6510223439) (lf 6510223439)) (node (lf 2007267) (lf 5682272791614206427148) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1008900883859898412) (lf 1071964475802632260) (lf 1543675923)) (node (lf 135802505339063) (lf 139646433312808) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 134703462531104) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 1008922871206674443) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624304824) (lf 7822320307239519846454) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587343) (lf 6493884492663606050824) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 747680004065984534) (lf 3244337) (lf 3244337))) (node (node (lf 2751766533) (lf 1144000075715117084) (lf 2751766533) (lf 2751766533)) (node (lf 44535120437257) (lf 9150620994035402981440) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 747687700647411744) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 909817289648668704) (lf 548869)) (node (lf 88255274378863047984037892) (lf 774704903586414620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039095304) (lf 954873077937373256) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892581) (lf 7453232278088559411208) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 954848892238331932) (lf 8191246171619522560036) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1008900880973791272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 9150612004428334268512) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 828744804203675660) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 1035922479140667403) (lf 936859785516154954) (lf 5570256915)) (node (lf 100617327796375) (lf 819749695953223724) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 1103475378200330276) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 116555346771979) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 900819988146356278) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 7969624018563054534664) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473717) (lf 936831191234117654) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3539315) (lf 104465953177632) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 864776896133988380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013001) (lf 9150593976835685220424) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164705535475786) (lf 882806691161735176) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 702640716170477700) (lf 1144000076319801372) (lf 1071957877524906022) (lf 702640716170477700)) (node (lf 12819243183) (lf 900825483422728232) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 1144050653250650218) (lf 1728659) (lf 1728659)) (node (lf 7986798679) (lf 101164465258508) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704491029) (lf 1008906381149601846) (lf 8781541999571487998020) (lf 5704491029)) (node (lf 16644571321) (lf 7822320301741961707564) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 1103496269055787046) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 855765297221861396) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 136348502523990) (lf 2214846487) (lf 2214846487)) (node (lf 5704818755) (lf 8412724203990356328502) (lf 5704818755) (lf 5704818755)) (node (lf 123709958095056) (lf 8781316786604770230280) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440961) (lf 7453250300183650320406) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 999917870841004064) (lf 4630814725)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 1117009263874195540) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 69826438291535) (lf 7674737322161552801800) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695883) (lf 123151745089547) (lf 7969849217236121141290) (lf 1695883)) (node (lf 11215908654132681310224) (lf 1144024264971190312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237829) (lf 1103500665089097736) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 828753600296828940) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517546408279781031942) (lf 1035933476472012864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956079) (lf 1026915279752052780) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810525) (lf 134703463465030) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 1117018060974129252) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 8486403099391829803072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603340847750594596) (lf 7231817306008113594376) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457357) (lf 8191237156723686408214) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 139647037456395) (lf 7453277329477995986980) (lf 1122439)) (node (lf 59926672416805) (lf 9371954881531346681884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448523) (lf 1026943867054456918) (lf 14027448523) (lf 14027448523)) (node (lf 16040730801) (lf 6272559594774731063308) (lf 16040730801) (lf 16040730801))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 8781623053369664536624) (lf 3288604689)) (node (lf 1499191) (lf 123152416636968) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 134702523645972) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640382) (lf 909828289194442764) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972959241) (lf 1026930672914726923) (lf 5972959241) (lf 5972959241)) (node (lf 1144019320927797406) (lf 9371981911925203976236) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364418639) (lf 1103503968455868496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457321) (lf 7969876226739257507860) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 774704900767809564) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 1144019866924793920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13208400242012121219142) (lf 6272631650169745866760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 972862187813208090) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 891803990382395424) (lf 286739)) (node (lf 125355869642914) (lf 9150359765465805717532) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013063) (lf 954873079279550536) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892553) (lf 7231889363602151653384) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 1008892087498440732) (lf 8781623046772594769956) (lf 614411)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 9371981940512506298464) (lf 14027399313) (lf 14027399313)) (node (lf 1108019663920054450) (lf 6125012663782550487052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 1116987273641295879) (lf 7305793463174249873470) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 819749697295401004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 1103489671851704356) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1117009265149542484) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 8265096208204882935862) (lf 5570617411) (lf 5570617411)) (node (lf 53332287299617) (lf 666607513789169672) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 6272631657866327261206) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3424633) (lf 118759604551712) (lf 1597587)) (node (lf 1035923583015338118) (lf 864776897476165660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 999900281473581064) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 94560953106443) (lf 7969876236634862157862) (lf 139275)) (node (lf 16040452267) (lf 1026926274868150312) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1103466580228128776) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 936825693675978764) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 1035927976698888203) (lf 7969930297422576746566) (lf 954848892909928580)) (node (lf 172627486654490) (lf 8486403088396713525292) (lf 172627486654490) (lf 172627486654490)) (node (lf 136354476007624) (lf 1103489672254357546) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 972858889278324756) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1026943869403299936) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1026920777712959542) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 6124994647185017716744) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7969786155846221561878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 96218878664867) (lf 9150539909450900865052) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124504285802430476) (lf 1008922871877861460) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040911055) (lf 7674755336560062316552) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 126452897726504) (lf 8191327239711350259754) (lf 1433759)) (node (lf 106114751766673) (lf 1035944469373550632) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 1103472078054785036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 893021) (lf 7231889365801174908940) (lf 893021) (lf 893021))) (node (node (lf 100065692762246) (lf 1116998268757737483) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372719) (lf 1144008871808516140) (lf 106115691372719) (lf 106115691372719)) (node (lf 761941) (lf 134706147819630) (lf 761941) (lf 761941)) (node (lf 3326241) (lf 828755799856988180) (lf 3326241) (lf 3326241))) (node (node (lf 53330676293649) (lf 126450951569419) (lf 53330676293649) (lf 53330676293649)) (node (lf 56629748359235) (lf 954868679890862144) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789637) (lf 738665108095631368) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 8191246163922941165590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 774704906874748956) (lf 882806693040783396) (lf 1122313)) (node (lf 11068532859376786243596) (lf 9371972895929856196636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 1144037459110920278) (lf 13893198023) (lf 13893198023)) (node (lf 1712305) (lf 7231790286609372577804) (lf 1712305) (lf 1712305))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 972881985465417790) (lf 11879456909)) (node (lf 1396180759832092694) (lf 125351439925288) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 103367511432038939215151126) (lf 1103472078725873686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310388927) (lf 8781623033578455236620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 7379562420672666271798) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 5460866824533992112136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 7969930269934786052116) (lf 3391789) (lf 3391789))) (node (node (lf 8338730055520019054755) (lf 954848888546983964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007367) (lf 7231862342004387381256) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 6494019610548032061466) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 999890383049900064) (lf 1106053)) (node (lf 125355869642884) (lf 819740899860201500) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 1026930672914841672) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 828759097586614280) (lf 16711983305) (lf 16711983305))) (node (node (lf 1663115) (lf 1026906483658555403) (lf 7969786164642314584102) (lf 1663115)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 7969885257028256448574) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1103503965503078436) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7305604288900155785236) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 123154631229526) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 9150539923744552026166) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 828743704423596040) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391803) (lf 6494001593950499291158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 891820483057057824) (lf 1409359877)) (node (lf 26940786663461) (lf 900805693153017884) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436432453) (lf 9371981927318366765128) (lf 5436432453) (lf 5436432453)) (node (lf 7315693613) (lf 7969849198544423469064) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 105562176487464) (lf 8781541983078813581350) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 1144019866924613672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200349672429731860) (lf 1103475376321282056) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577781943) (lf 6493992581253686394892) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747780) (lf 1144014369970962486) (lf 8781623067663315697738) (lf 116558702747780)) (node (lf 12684992669) (lf 954857684774584364) (lf 12684992669) (lf 12684992669)) (node (lf 14967005387) (lf 1103490772168654896) (lf 14967005387) (lf 14967005387)) (node (lf 3408153) (lf 828752501322055700) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 123154362876000) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 9150620988537844842550) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 891813891356016662) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 95668988559498) (lf 1035913683047989276) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376005711) (lf 1026937270387376212) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 8191327221019652587528) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 136348502523944) (lf 972878686393663536) (lf 1187857)) (node (lf 864788446912544912) (lf 123151745466408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834291348) (lf 1103489670241091596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 7969759128750899150860) (lf 2007229) (lf 2007229))) (node (node (lf 1543675913) (lf 954873081225707592) (lf 1543675913) (lf 1543675913)) (node (lf 140200686117023) (lf 9150593961442522431532) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 1103496271069052996) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 7969786154746709934100) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 1144040757645852683) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 954868681233039424) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369543845) (lf 855758700152094728) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 738675003700281370) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899282953) (lf 819740903416971292) (lf 999900283352629284) (lf 4899282953)) (node (lf 97318390243469) (lf 1116978477548781596) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1144039658134208598) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7969660049559096819724) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 94567328825388) (lf 936856486981271620) (lf 14027202705)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1103500666028621846) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243271870) (lf 6124994653782087483412) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 711654513434574986) (lf 116557292945492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 864791191127326774) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 6051162634893771505672) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 6125012669280108625942) (lf 3522861) (lf 3522861))) (node (node (lf 6778298403) (lf 1035913683047612444) (lf 6778298403) (lf 6778298403)) (node (lf 44535120453641) (lf 9150611986836148224064) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (node (lf 3375461) (lf 7453250302382673575962) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 882802288551657504) (lf 1597573)) (node (lf 56628003282983) (lf 819740901202378780) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270277) (lf 1144024264971305032) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 7674638242969750470664) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 86321394720901) (lf 85771235967004) (lf 909828290939273254) (lf 86321394720901)) (node (lf 7449468967) (lf 1035927976698888232) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 9372063007504822370404) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 738667307118886924) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329107) (lf 954863185621057590) (lf 8781623061066245931070) (lf 1946329107)) (node (lf 136352328261814) (lf 8486367059599694495788) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 1103486373450989606) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178765) (lf 747678904554356756) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 126452897726550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 1035927976699150390) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 7453151213295266594824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 7969741119849947774998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 936857579513495584) (lf 2483134469)) (node (lf 1333091880732508196) (lf 900805694495195164) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5033730061) (lf 1008922871206690900) (lf 5033730061) (lf 5033730061)) (node (lf 15906676909) (lf 7969876220142187741192) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 116553870016523) (lf 7305703380186586021930) (lf 1433745)) (node (lf 35737416572945) (lf 1026930672914726952) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 1103489669972656136) (lf 119311307530437) (lf 119311307530437)) (node (lf 25233924214) (lf 7453223273088327909388) (lf 25233924214) (lf 25233924214))) (node (node (lf 3691241495) (lf 954868679756480523) (lf 3691241495) (lf 3691241495)) (node (lf 4362592303) (lf 954857686116761644) (lf 4362592303) (lf 4362592303)) (node (lf 122060556353690) (lf 1103503966308384816) (lf 122060556353690) (lf 122060556353690)) (node (lf 3277083) (lf 7674584206371291693076) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 8191029983444245594120) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342667) (lf 1071957876451164182) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 109960223064075) (lf 8191120070829955956772) (lf 73735)) (node (lf 59926672416811) (lf 8412724189696705167388) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (node (lf 16040960209) (lf 5682263784414951669772) (lf 16040960209) (lf 16040960209))) (node (node (lf 5435957261) (lf 139646432772107) (lf 7674737344151785357360) (lf 5435957261)) (node (lf 2523172) (lf 136347495612456) (lf 2523172) (lf 2523172)) (node (lf 48934106488855) (lf 1103472078591655956) (lf 48934106488855) (lf 48934106488855)) (node (lf 134156258083004) (lf 7453277316283856453644) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 5972877321) (lf 1008916276754251848) (lf 5972877321) (lf 5972877321)) (node (lf 1144019871287656622) (lf 9150611975841031946284) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832803997) (lf 1103500669249847366) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 936849887495585812) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 139647305891946) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 1026926274868330560) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365607) (lf 972852292208558088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424599) (lf 855768595756744730) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900799099506311300) (lf 900805692213133323) (lf 7674728330355460833316) (lf 900799099506311300)) (node (lf 130303739076749) (lf 864785690750451752) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 136347495776342) (lf 6510223433) (lf 6510223433)) (node (lf 2007251) (lf 675616912067182604) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1026915282100977708) (lf 936857586492899398) (lf 1812111379)) (node (lf 101717107859607) (lf 1144050653250650152) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 134704133701664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 7010438369321756573716) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304816) (lf 900819986804178998) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114587295) (lf 828739306377019400) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 792716001010778134) (lf 3309873) (lf 3309873))) (node (node (lf 6778331173) (lf 6715389547731715719196) (lf 6778331173) (lf 6778331173)) (node (lf 48933166948361) (lf 9371981922920320254016) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 765702099425329184) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155659) (lf 3457383) (lf 972867685371379744) (lf 155659)) (node (lf 125905692565667) (lf 8264916049926136627228) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 8265096218100487585864) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711999717) (lf 7674593206973476683784) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 85770967367708) (lf 8781541981979301953572) (lf 106507)) (node (lf 8707709974640019669132) (lf 1026915279751708712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 9371972933313251541088) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 972891881070067792) (lf 10134659219)) (node (lf 105015642742935) (lf 8264961094718503436332) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 1103478676735262756) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 8191029990041315360788) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875768844) (lf 116557561544788) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 9150485880549023481910) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 8781280757807751200776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 972859988789952534) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3252619) (lf 107764488110112) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 9371954905720602493000) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535475754) (lf 891813890416492552) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 774698310208405636) (lf 1144000075715018763) (lf 7969849215037097885734) (lf 774698310208405636)) (node (lf 16040468655) (lf 954868679756480552) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1103458883646619656) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 855760899175350284) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 1008906381418037302) (lf 7969930296323065118788) (lf 117108525670547)) (node (lf 4228210715) (lf 900814489246040108) (lf 4228210715) (lf 4228210715)) (node (lf 123159866671304) (lf 1103500667102363686) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211535) (lf 882786895388737556) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 136347495612427) (lf 4228128799) (lf 4228128799)) (node (lf 6778560579) (lf 8486511180285328752694) (lf 6778560579) (lf 6778560579)) (node (lf 123709958062288) (lf 5682272789415183171592) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506497) (lf 7231916392896497319958) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 1071975465952673824) (lf 9463472261)) (node (lf 7181017131) (lf 8412670146501176623132) (lf 7181017131) (lf 7181017131)) (node (lf 12249052440094292082700) (lf 1144030862041071700) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13503516619794991923246) (lf 7969885227341442498568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 125353386082344) (lf 7969876238833885413418) (lf 1302663)) (node (lf 106114751783085) (lf 116554004594728) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237781) (lf 1103503963624030216) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775325369) (lf 7453232280287582666764) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615985488019) (lf 1035933474257109003) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956063) (lf 1035922479141011500) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 134703731900490) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 7453232284685629177876) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293661) (lf 1117018059967332363) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 900825485704495168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603336999258325028) (lf 7305604282303086018568) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490125) (lf 8781532967083465801750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 85770966990876) (lf 7674638258362913259556) (lf 1237127)) (node (lf 59926403915789) (lf 8486529180390187106332) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 1035951066443415638) (lf 14027448519) (lf 14027448519)) (node (lf 1941713) (lf 6493920523659648335884) (lf 1941713) (lf 1941713))) (node (node (lf 5436088337) (lf 900814488306286603) (lf 882809992917844030) (lf 5436088337)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1103489670777962516) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 936849886958714892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261056276323024916) (lf 1026930675532202056) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1581121) (lf 1116987273641803820) (lf 1581121) (lf 1581121)) (node (lf 69825364418591) (lf 1103512764549021776) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 7674737328758622568468) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 819740897712603164) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 8412724209487914467392) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13208400242012121219110) (lf 6493992579054663139336) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342687) (lf 6272631660065350516762) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 909818389160312864) (lf 548883)) (node (lf 1026915284114751620) (lf 7084369465202851627036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 9150539933640156676168) (lf 14027399367) (lf 14027399367)) (node (lf 16711999689) (lf 7305676339897124077576) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155211) (lf 1008892084880637963) (lf 828755801064947750) (lf 1155211)) (node (lf 3288719399) (lf 1144008871808172072) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1117015860944126048) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 7674728344649111994430) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1103490771363348516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1144030862645379156) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 8412670160794827784246) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 6051198663690790535176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 6493992586751244533782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3449251) (lf 122058139484192) (lf 1597603)) (node (lf 1035927981061849222) (lf 9150449837458353291292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 9371972920119112007752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 893035) (lf 1071957875511640072) (lf 893035) (lf 893035))) (node (node (lf 253969) (lf 94567328481320) (lf 7674737338654227218470) (lf 253969)) (node (lf 12819226791) (lf 1035933474257109032) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 134699301470216) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 972854491231813644) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747794) (lf 100064618692662) (lf 8191291226307494019142) (lf 116558702747794)) (node (lf 21072527386) (lf 900814490588217388) (lf 21072527386) (lf 21072527386)) (node (lf 1117015867454554312) (lf 134702523875376) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 999880487445200916) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1026943867054456843) (lf 4228112407) (lf 4228112407)) (node (lf 6778691653) (lf 9150611981338590085174) (lf 6778691653) (lf 6778691653)) (node (lf 7181475939) (lf 6493929528659879837704) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 8191147084731138834454) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 8191102056431446442020) (lf 10000375941)) (node (lf 783720904639398026) (lf 9371900838335818137628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7969903241739952013320) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 126450682626059) (lf 8781623050071129653290) (lf 1695903)) (node (lf 12953460909) (lf 116555346772008) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 1103475376589717516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25502253148) (lf 7305676342096147333132) (lf 25502253148) (lf 25502253148))) (node (node (lf 100066162565254) (lf 1116998270033264704) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691372703) (lf 8412724198492798189612) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 1103500668712976446) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 7453250299084138692628) (lf 3178789) (lf 3178789))) (node (node (lf 87046201075363972919820304) (lf 1117019160485757030) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47834058006599) (lf 8265096213702441074752) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789605) (lf 747672307484590088) (lf 15369789605) (lf 15369789605)) (node (lf 3277139) (lf 7969930271034297679894) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751537157) (lf 774704900767711243) (lf 891813892295540772) (lf 2751537157)) (node (lf 97318390292645) (lf 1035913683316555804) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1035953265466703958) (lf 14966972619) (lf 14966972619)) (node (lf 130857723101360) (lf 7305577262904345001996) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 1071961177267748926) (lf 14026940557)) (node (lf 1396180759362191382) (lf 1117018059967332392) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 103367511405016791359471638) (lf 1103473178237517846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310257855) (lf 5682272796012252938260) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404098780955983101962) (lf 1117002666804314123) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926222913568) (lf 864791189785149494) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357382309134366) (lf 5534653800828964536328) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 8191327227616722354196) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 85767678656540) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 7305649318299359805448) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 828755800259641370) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 891806189405683744) (lf 1138821)) (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 1035937872303800392) (lf 119311039013061) (lf 119311039013061)) (node (lf 2040009) (lf 7231916385199915925512) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 1035913685262712860) (lf 855785095410728998) (lf 1155085)) (node (lf 4228243499) (lf 100061329932328) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 9371981942711529554020) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 7305604284502109274124) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1144008872681259052) (lf 7969903271426765963326) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 864785692227010604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1103475378334548006) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 125353386082390) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 9371900852629469298742) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 7010429355525432049672) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440955) (lf 828753600967917590) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 936856480001851424) (lf 2483101701)) (node (lf 22542605918217) (lf 8265042150715703230492) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529803) (lf 1117002666804592712) (lf 7315529803) (lf 7315529803)) (node (lf 892973) (lf 7305793433487435923464) (lf 892973) (lf 892973))) (node (node (lf 1187979) (lf 105557411561483) (lf 7969930279830390702118) (lf 1187979)) (node (lf 1450033) (lf 954873077803057192) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1103478674856214536) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1144050661371723958) (lf 828752500785184780) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1237015) (lf 900825487650652224) (lf 8191327260602071187536) (lf 1237015)) (node (lf 105565801250972) (lf 8265096202707324796972) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967005339) (lf 1103492971191943216) (lf 14967005339) (lf 14967005339)) (node (lf 3424537) (lf 7231862348601457147924) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 123154631311456) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9371981917422762115126) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 936849887629803542) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 85770966892555) (lf 7453250307880231714852) (lf 13221666949)) (node (lf 1417261) (lf 85769021210652) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 8781623031379431981064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 136347495235595) (lf 1071957878195994672) (lf 1140957193)) (node (lf 12282388643) (lf 125351037157416) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 1103496267310956556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1941725) (lf 828759097855049740) (lf 1941725) (lf 1941725))) (node (node (lf 5972877333) (lf 954873081494143048) (lf 5972877333) (lf 5972877333)) (node (lf 140200551833775) (lf 9371954890327439704108) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810589) (lf 1103500669115629636) (lf 1810589) (lf 1810589)) (node (lf 3227943) (lf 855785094202769428) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 136348502524010) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 9150539929242110165056) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 882780298318970888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 747682203089240090) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605864921497911300) (lf 864776899422322716) (lf 1071957877390688292) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1144000075715657756) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 126450951569494) (lf 16040845519) (lf 16040845519)) (node (lf 203417570787410) (lf 8191020978444014092300) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 936845489248239752) (lf 1008900883591462956) (lf 972885284000301124) (lf 936845489248239752)) (node (lf 105015777091751) (lf 1144040757645852712) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 134701180551200) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243140798) (lf 6272568606372032331796) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1286173) (lf 116557561380948) (lf 1286173) (lf 1286173)) (node (lf 106115557171377) (lf 9150449851752004452406) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862863) (lf 6124949611188743929864) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 6272586621870053474326) (lf 3178801) (lf 3178801))) (node (node (lf 3020234789) (lf 85769020833820) (lf 3020234789) (lf 3020234789)) (node (lf 48933166964745) (lf 9371972915721065496640) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 8191093033839028895752) (lf 16577781959) (lf 16577781959)) (node (lf 3391845) (lf 7674611231267590848538) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 891809487940616224) (lf 1204359)) (node (lf 56628540153895) (lf 9150404801462079504412) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 8412724213885960978504) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801099) (lf 7969786148149640167432) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 936849888703545382) (lf 95118293082253)) (node (lf 7449600047) (lf 100062672109608) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1117019159479009382) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 747674506507845644) (lf 8523800679) (lf 8523800679))) (node (node (lf 237589) (lf 954863185889493046) (lf 7674737355146901635140) (lf 237589)) (node (lf 136352328261814) (lf 864785693569187884) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 1103489671985922086) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 765693303332274196) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651824268) (lf 126450683002891) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161633475) (lf 100062672371766) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 7674512142180183867400) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 972886377069330464) (lf 4630618117)) (node (lf 1333088032240467976) (lf 9150485866255372320796) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7315529797) (lf 1026937269984608340) (lf 7315529797) (lf 7315529797)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 9060401192) (lf 7453277332776530870314) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 1035937872303685672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 1103490769484300296) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161176) (lf 7674584201973245181964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5838725143) (lf 105562176667712) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 9150539918246993887276) (lf 4362592287) (lf 4362592287)) (node (lf 122060556288154) (lf 1103512762401538096) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326235) (lf 7969732111551181389844) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 1035953267681312868) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276696404162) (lf 900825484362317888) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 8781325793804024987656) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 7305793441184017317910) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 9060401163) (lf 828759099465662500) (lf 188423)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1117009263874359380) (lf 6375989319) (lf 6375989319)) (node (lf 16040960177) (lf 666609712812425228) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731785) (lf 819749699241558060) (lf 7969885249331675054128) (lf 2214731785)) (node (lf 2523156) (lf 139646433148968) (lf 2523156) (lf 2523156)) (node (lf 52232641470535) (lf 1103473178103300116) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 7969786150348663422988) (lf 2089087) (lf 2089087))) (node (node (lf 2214764553) (lf 1008916277022687304) (lf 2214764553) (lf 2214764553)) (node (lf 1144019871287656606) (lf 9371972904725949218860) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826911) (lf 1103503967784779846) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 972878684514615316) (lf 3375401) (lf 3375401))) (node (node (lf 12013838499) (lf 1144050653250650119) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 1035933474257289280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 999873890375434248) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 882790193923620890) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109960357789828) (lf 954848888546885639) (lf 7969876235535350530084) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 900814488306286632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 1144050653250650198) (lf 6510223377) (lf 6510223377)) (node (lf 2007219) (lf 6051207673089068548108) (lf 2007219) (lf 2007219))) (node (node (lf 5570207763) (lf 1026915279751708683) (lf 972886383511928902) (lf 5570207763)) (node (lf 135802102669479) (lf 7084369473998944649260) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 134704670638112) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1026937269984591883) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272048) (lf 8265042165009354391606) (lf 106115624272048) (lf 106115624272048)) (node (lf 1144037465621381278) (lf 7231754255613330292744) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 101165136347158) (lf 3375413) (lf 3375413))) (node (node (lf 3020201989) (lf 7084324429206577840156) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852041) (lf 1116998268758081600) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 7010510420318724866056) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 792723697592205344) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p38815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a95bc5f50459139627284df22bd4ad63d68712a2fb01748be52a580d2103c95252b38bca207c4014225844a02d2958c295240d4abe2a8915e8e4b017405a8725106e1c4c03b800324154ab616880d2a55701641e152a9860e0d92396c3691441192605a872d0fca205c324517d847245f2953c05d07ea0f6a8bed17d240d1ca605a87290e2e01da952c5fb07cd1cbe39780b4a547132429752a18c4210ba052c0bb0182029220dc58b08354a7e39280b4a417482c111517da2fa0b1240fc83f103e19da391c09b0e461d6a94ec05502554a6e167837c8ef71c5c3bd529986d20b12384c58b090108963848224a42f004c05a92170dfd48660499218a52f041c94a414d80ce053294ac067037a052a949c1dd05091ece3cf87b2a5230c5c190528f883a14aa946d2552517477c16e528980a209c40ee820a8e4f1c9c05a441b816a120420d8724a4d3024c9345287a4de0dba942c0ed05a94a0e1ba8316a447076c91152818d720c820a4c0670376052293fc6b9064949f615c836ea4f70d041b55279909a1e5641f8794a4ef492c3d152758c0a0842939c2df0f121eac41a9254a4e31b2419247238fca1c8a937c82d0f4949b61a09238a4d70bdc1be526983c60aa412a526790564952932c11f0246292a931c7e50e054986151822aa4bf1af492ec6cf105620fc41e525b8f0a1d9640d8764a4b302ec0638078a4af019c083814ca4ab1a5c35e52538d3a47b28e4c69d0d791e4e8e48792905b20bc41652518e5a02d2927c4890b5149368ef9248a49720fc3ca832a8fa720fc3e9524982a60b7a3d0c7a10f25491e35085630dcd49160db8364a4870d241954849909621248f1524188d6034a382c0eb0e0948fe19c92388ecf092c05a92170ecd48f60259180904f0194079842701011d5e4138756a47706ec17c814e8e2f209c38b414f80ce053a398c05f016a1cc40a2523985ba46f4195523790961e4a91ac0cf06c948ce16e9231a3be1af2053c08f014d489e3b3922705811c7e41c871ea40b4814160515f8cee1b3c8af881ca45f47c43735225a3e2478a388c71110921b9a908c67724221fd23a9c75510721d9a384d2250ead1c16047804701451bf63d980b50e121cba002c7530eb61bf438287130f620012916c7290169001600280768f5f209c3d7522b8eb61f943d85229809645b215fc09b057e1c7c913c8390ef101e602480788e631cc4912c8270e510b0e05a872d05861df6382877c800b00141ed5223855e01a417b822a8e7b205439e5221811e029290fc6090421487641b87528e7720e439d521b850a0a2404982ab2433077412a47ad906e1eb290bc8390e4d485605d82d4a42703ac03c4759820e0522399c733102a1d62908c84b103908560498214a41f1c143ad520d909a202e41f880aa4171d6c05a87050e5908561558250841b083400d8214a413107c03f520783ae0882902c0b50eee20dc3925203817602f41b2407f80ca01fa900c4c9026147fe2af85a4a3fb1a5c37291fba2a21aea8fcc06b07220f928fbc01d23eb00bc105407b809a01ea8f9c6e523e32124388883b90761b3a8a9c50316990d7e34b915286bb0d7c066835ca3df033c1b047918c961bd2387c70f0f2147b619587930e2220a435e51bda37a1e4a8f5c1e503ce1a328f4c21f1f391c3625a87d70d7e1c3441951b98a9246e28f3c54b038a16428f2c6990d75478e34b86e6a35346a43c951e185be477e4158781907e1e028eec82b0d7d1c2e385882d0d75476e416870b0f4a0daa8ecc6a507a613aa8ebc5490b2147560df8361238703442bf45938d9e164c8e1883ca3a71abc34783190d9547463f7870d0f4e0db28e7c1df00611e8638887a0a39b1a8c37351cb83960db28e4c7110f420db28e3c7a10f17212c3c551c58fa6470e41f87eaa383071c1b647838f060db438587a4a37f21248dec84b0efd46ee16f81e18d9e07843c151b988fa163a8dbc14105d946d610f82ea9043208433b47438e861f5641787d4a3671aac37a51b18f0e05ac39cc70d0e7146be1e991ad80ea389a8d5c3750cde1b5c36485a8a353212c41451a78e161e3c17651a589d6468e3e887db90961f6a8d0c5bd0d19467e3a1919d905e1e0a8cdc2d30596034a8ccc65b0db916f6015802d0b79465e3548501028213b28cac3330db9464e154824ea323163c8c7c82d105e1fb28c6c6a306860baa8c5c4f7231312542595187803200b41e0518580ae0f228c1c06501e201e28c0c065085201fa8bfc12b005608428bec753106e1dda8bdc3310db90f8603583e0a2f30f8c2f6c5ed0bee1a328bbc0c5019600c28bac6cf0ff20786417884083bf077c0f0868ca2e701ac23683e0a2e311dc0694f6b9ede3c1c26e8f6aa2df019403c516d80ca109c03e516b8d1e1aac365516980ca03c403e516780ca108403e441b906e1f2203dc06501e6106c03d51658d9e0dac41e883f0f45458e34e85190d7d458619a86dca2bf212c41d515d855a09428adc6bd0b8a456641587f7907e1fda8abc6cf0ee2206c42144838906122c06951558d2e180c31f91538d7a1b948a8c829229f212c424514d8d36141c35f514b8a2a1b028a4c69d0d7d451e24f84a10061451619d8328a287078c1548232a28313f423e913aa27f44fc27f8503178144fe5df851517b544f65f18bed09fa2f2289dc3d30801) (ReplayFast.packedGroup 6 0x15cc2a98861010a14f40b8892d24a61bca496c6530ca2034c3e1c48f0b49111e4968983119e26cc04680870a9e4dac23c848912d60ea422387c30faa462c4cf53758ca6034a9b5c8cf13664d862a985730b49251e937836c925b233c4d98573125a1bdc19c85530b46147c4cf89d126ea4daa496c6ab13a21acc496899f119e26cc2b98553128e22644e685a509124d844b587c30a0620b48a45361811a021c23c85510891251e349808701164dd44a386dd0c5618e431d935713824d84482494786664dac19d8946a6eb1e5c416914ca4a71aac4e886b3125a022419c9252a6af18ac9ab5373824a06129b8c77504d54dbe27c935c919f233c4e6c62f13994d9e91b8740919f4d9c044808701164dbc2a2854b0a8e22644c186930dba0cd4482832f0f321dc413581f7119d4dbe044808b26db20ec91b832ea6d70224045832ca6d30b3c33753678c5615249ab9365900220ea9b1c08d01164d529b0c8130eea4d7e13581f9119d4d7692e86bea6b7022404381c703054d66234848f01a54d5e046808b0c7227044e693558b5e18a29a9c2ab24894d4600c820a880f0e4420383e0a69f014c910534d80aa084295ac3db256a01da9a5c69104214d262ad819ea1b70fc41fb90daa68f06d40878174a68b03c48b3c04d22cd045e0ba81170a754d0e3898076a683014c053533f884a020299ec65f0db917fe234857e8bfb17f42ff868ca67709dc36e53398aba1b7299bc6b30de50e761ce839b0d194cd61ca83c0a667119c1f15331826215740cd532f8ca21bca996d2d104d14cae0f082e0a65300ac095532786ee1b72992c6690db94c8e02780a6a64306ec152837505f20d6a153c2a705a94c7e33586dca63b16b42e4531b85aa4c660688490a62f06fc1ad5315809e4882989c3350c760a1a95fc2a5037e4afa8b8c1bf22e14c461c283d8a48306ec0339240a61f1534367530d88e60fa28b8c2b322e14c2e23983e6a61306ec425530787224c1623983e0a6071b3c3ce8328a6030b7497fd1bd065145b6079916ca5fb119c1f052fb8be60fa297cc6670db909f613e827b0db94bde308820ca5eb0e441f052f384264bc601783c2a5df1a3c36e52dda5ba0d6a976c6f106b94bae010820aa5d3154491352e780a24882972c1df04254b8e383877ea5c3012c8b752df8de20d8296ec2b30de54b6e023922085071ea4367427f85061b6413f52d98de20acc1b152d7a2ea1722960c3eb09211f7e3ef87cea54f06ec0a752a180a24a7e0779220a53303bc053525987220f12915c04f0155489e36783978f520db21cac397072a1a32905c1ad0f5545fe175917d8f161dfa0eac28d04b20754913824aa2f301248b7513f904a1fbc2c7513d820e49640a542bf81b600f413182be888b11143e388249097041c0a548478fe621168ce82dc908710441f3431587d6481a186c30d0d0a0c52420d22b07b50afe04382be8e47021c391483f80c2482a112c061044920f6035917890730a3c8be400580c60012384c4550e1120de1489298905f0234950482380aa45fa410d13f22791cae032872a903701ac960481988a64a9a40bc055041501de02e807684430184110424b8116092a0b7c08902dd0f6e03183da8137021c04d43d980c60f621efc06307bd0f7603183dc844f0184113422380c2088a0a2c05f028910be046842e80f3019c03c480f905e2082402c82f10091f7641787dc8f6f20bc3db478f905e1e3a3b1c82f0ec51cde41787368ff320bc3fc47f1907e208a3e0c83f0f811db641f876c8f5720dc94f46fb906e1bea3d4c7ab0f511e763d5879c8f131eac3c447758f561dd23a3c7ab0e8d1fbe3f887ee8fbf1fc43ef47d78fe21f5a3e3c7f10f8d1eee3f887ba8e8b1fc43a248099036203a403c81b100d1f1640d87c48f73206c3dc47fb90361fea383c84b0e0d200642588088fcf212c400479f8f3e20623f2c79f0fcd1f363cf87cc8b671f942d948158fca205a24dc81509351f8e40a87e28dff20e437f475190721d42367c8470d9d209642286ce904720f4367481d90861b3a3f9c8410d9d19de41286768f9f208c33b4707903a19da2d9c7f30b65126e3e7849a80271c1c00947038e06004a380c70100251bfe37f80128df71bec00952d585560952958c06125614a9623392a4a4c301a493051938126464a055c08f015508ae034822a88670254219423380d208ca117c069045d08b6034822c846301a4118425581260952127c093049d0946049825084a7024c12944cf8d26133a1f1c06b07c5054603381508103019404040a3811e028a054c08f0151052e033814a8baf1a442eb44d58d261352268c69309a1133634984cc89a71a4c269407d80ca01f2365c68f0d9505d6048817487cb01ac1f243e780d60f9a8b9c39922e54b4e0259168a45303cc914514380d2450a920c2b324811d660338758a5a31e143b8c81b0ee1065e1988280832b065c36d819487d301ac1f452078d9214b23dec79f0f791c8e14780db240e096c3915263810e036c131803d01351d6e00992630eb54b3e0fe915aa59b076c15892b780d24ada965c02f078d4576049915ca5930ab432c52c780ca012c03e52c588d219ba395c60d00f902d639580b4a427011c0329212a587012c8c152c1882a01f295fc0f5257b11a40694083809a020a95dc0d3004a052a95cca7d0682)) (q (ReplayFast.packedGroup 6 0x49409984b50ce61afc73493f71055515e31f83390de951564198825229250224d5d41d11c2507c4d54f0f9e463c3c0bd8e68a8a7154ca1c54518f020b7a4d5c025002e024c04888ef0262048c16f877f0f1626ac47a544f824a513616f8789106a1afaa25c62f12153a4e04780170126009c10882869cf73a8474983271cf5512628e84cca88f1714a22c7fb0f09505e198808f01260b3ca0b5437823e0b7aa16c333011e0244a1b5379a812249ca1693792887507c48f4815902a4942a20cf1b02f639829d6d3ad0d9d39ee04780911cf63a4aa01c54512621a742aa8553280650fe31b935c9db3097c12c8ed8a87b1e0416e4eb99d72096c83048cb83ee0804465543b8b5e1712786cea1048e3c32435c86b064150e604a80910ae614fa786c0c301820254048853f0ae60d94a068e929d43024c7868ea102f605f478f4ea19e1a023c0498e6502f23a82a1bc55b03354de62a3850b104a1fcc3eb9378a86b247c4be9433a4ba458a435c86b28630ccc998542f8a921fcaa16c08f01220464091819d0aba247a435c86b283f02540488f258aaa507a777c1411ddd21ae77b886b10ea247c16f87870fae153ca1589229def047c091888490d73bdc2a6886a9def009400b812b283a024c04882df0efe1e2c4bb89ab8d52050477b82ec90d7009400b812b0186009c11580b722de50740498091135621ac16f877f0f0e1e2c3eb8f25285a36240a0888aa85b05640b28ef705da19cc25a4f259e3a363477882e704723c941ba8f209ddf3bbc72d817b1de13bde77b83271ddd50a635491b69357009400b812b018602dc8b7941d0182025404894290a7e15042af8493285a15cc1b2942713560b7c1a487871dfa365c3eb815d096950b64ca82df0f0e1f5c28684b4932b509c4ca5429804a005c095855328520b7c3c387d7132a50ae24a84fb096950a628681c50d923cb2a13c54f0d52050427d812109da468c25a5425896a508e16f94218f121f62998c08f004a005c04893310329507e24e8540a837005c013820a9cf7506c1738eef1ee605fc73d541d818200940a845eb8bd61a32a0dc08f01223f5c785817f1d1950669a58286a82f18ec14254158c62091c197862710121e62a09c81d0ff6170a786c08f012602447478fd902fe3c32a06c931069227729ffc017004e08429b2d3650c4d3a9ea0586bc9d27023c0488ea71d25469e34e940c9d4f4ffc792817d1d4d3f768d3884e9d273a4c7ee5411a8160bb2a07c08f01223f6c748817f1e1d503617686bf28171c3c41a54098c6224c2a03c69d05be50168be82eca807261c28589b69d3305fc0bc8e98a6fb4df43f95401a74612ca788c6db07013a4e788817f1d254ffe0bc817b1cd53abe0be8eaea7fb0aa40f1822ca7f70a8c9f953f995960eac55b44eb8ce219d427553f78f021fc413382e2a60718c41239302a7eb07a40f5868ca7e7076c11653f1a5320cd491046fb80c2074c37d53ef8bc20f729f6c08d08b61eaa9f5c0db01ca35ca9f4c5890b1a394a9f3c0e101c6419a9f2c69f0dc94f8e87b83fb220d4f867ae83fb1eb14f7e23a83e6a7bb04040d5805f0e4e48b439886ff0eae0f541134849909220a29edd1590d794f662d785c8a7af10e421a8e6ca7ab49748a453d39cea057472d53d186361b2a9e7c3ff07f63f0a9e6c05502614f2e152835aa7930a9416a53c78fde20929e2c0930556034a9e1c2af04554f0631d80a68e2b1bfc38a53bf80b2175410853bd8b721ad434653bb81a202fc116801b00f94ee60da810f02a14ebe23693aea76f06dc155835aa76b09e49d9c0ed014d4ec68ce87a4a2a30d248a491510dcd4e861528364a57f4afc1c0539586720dea95fd2bf0b514e2e10f909693a316b42e249cd892a13d425a49b38fce1fd244cc4951131260e3f78852913313d492384b50faa213a223c5590db90f262ac84cc826b04240ba412f826a00640974183939a0f249c5818287931d140448087079222649c5818502324e549cf898283071d1404383c9113202240c18185088e07144d944478792226422389d10a3e04944c15395a7160f249ca8898939b2734412938b87924e2a9abc5710865241624e84cc879324142ab83c8920b111c4e88089010e022c19a8905065e1e643b8863704d608049d049c18a3e4e7a1e4c44713a21a3c36e862b0c7618e49ab89051382204c3ba83c8a75f0e641f153ad8e8e06129d5c7f910194ea631c86dca74f1a3c9afc3350c761b721e4c08701164d7a1dfc3bf003a0f229d2c05907914e8e3eb8824a74318444e0539f8aaa1274267539d8c5a4d8a9cdc7d30fee170c33a84b2a7331274269539786820cb2223c447270620aa9cac089010e4dca9c9c1ef05b927561dc84d4888f111c92a89d4a7230d0c176538f903a2024314538d90021daa9c5c55111314e2643093878f2e467416f5385905a1af2386c4f90e194e0e3ca8860a7031f4c2b187eb0b1d4dfe1d184cca6fb1f5425a537b8d2e1afa9bcc82d096a19cc35f53778396165a9b5c5b70b6a00c29adc54b26b54ab624e853aa4a71a0c29d496b85924ab2467c79d10c30224045832e888f233c4d98573088e1a0c37986510aa6218404284a312d6267e219853e92d71a0c37986f7036e24b2223c8cf136615cc2a98861010a111c44c853d12d605c449686f892d7111c44c88cf1366) (q (ReplayFast.packedGroup 6 0x19b47d68239117e230c45891a3117612742aa84cd08325182a57d461002a008430a8211063251cc3368239046e41a2a56c159208952ae1e988cca953140449289b1043e230aa53c06b00ce019472a8dbd09ba3922a52c8bf1242087c305899ca94751a4032949d1c5a51a4a4e806700d644248808fbb07ee1374a50c61712b1527e4ce8921043e22faa4ec0cb018e1b2ca4dc6ab0afd5266715815b1b61525639994951b2a019c032949782a636c2a4ac0670e66524e0328dd28e671ccc0ac815f1df51cce79181551efd05161138733028952466dc81531b3d523e00f8015026152360ac902ea91705540ac8f2ea913019c0328dbd1bbe054c6d154879186072c45a51a38a8e468aa42c06b2201520e1a191cd06d652063d48854a8ff25740e58936a8fb05640af8f02a8f7264c0e5893ea8d31b24a3448fd83ee07f447e54798aae1b72a34c617019602e42489468a8ef019445c896928e21784a378e2ea8eb01ac03380651f6a389c0ac9028a8e722fc0a088b0a8e301a40328dfd212208ec824546f847208dc82f546d917251ae48d821f12d151a603380651f6e38a40ac902aa8cf08e486951d9802a008410847df8d4a1f7c8ec54658c220842a31c06900ce0d441865461819602e424851a3892a517c8d19196a8bf048c4e6545d8a0613fc45c84891185506636a9418a8b710a4040544b851e20fa002c005044550e68e3836ca86306d40a55427870a0fbc1ec541d83a6503e14e8222a81304c409594038aba1332323c0470c8d48260269208a7ef00740118029005e451c268536f88ea0f8a954c2af25514c8e35986f4a5770e843464815852a089a3cfc11302a11da60c481348c8f03ac03e42bb80c61784046862103ae0aec11186470eb90aee15d824b0ed2191e3cf864685770aec40a8646a41b251c36050ef831604d2861cfa30d190486090836d096a1f543d24fa388e20e842194f0d90021dfa777c14b062d3b4e08f8123148d3b360118015249e0f0a440c11f02462202750c20103ee231a73dc067257526f6034822d004e034a4d5c82b0fee170a4d1c65b23652656325898d8d621bca477c63311dd261e024807e92fb511416f49778fb2257e3c482e092470eb448bc5af0b85242e3399424920f156c2d248f58d660d4437b48ef8756170a474c6d906f922a6312920d0dc512b633a84ad0b9122662a38898913b4c8c0cc48918c6e0264226c81d0f8a1132445c63503f20ae4136488580a602aa43ad41710d521c621a909890d721aca0e8875110a50b4454888b11ea21c43658891121521c6438808f004a005c048851f025a23bc0908eee9123031406180c10d5a1aac483865906ca245c320834921dd222e435942d283a2244445889d048e024c0a08fa2912321aca16941d112223a412380950122268ca0f85530a7e15044c3855f0926509a474c025002e248c2ac812d1d41224619c8891285a23a2491c0c30182024c861943906c924462a78121285522a6442942d115221ac48888a30132248c12389da9247023c0498eca910b507c44248d986721e463588790910b22a4442886b1246184c46c492784c63b2a46cc8d9131a24440148017004e27241e3820f075e07e48364923931a26f406280b70052005c7868970919707e42e54885a862507c442888b110a21ac0478029002e23d44bb88cb12b602641d483c11dc123ee04a80910aae14fa442d431110923a60128017025639ea470c1411f75224606180270455221643a886b012a0244a0f88fb0a7e15042af849311d2031405b808f0126232c2488891110a25f44ab809908fa3b4c1238986912318dc448854711c1232e0128017004e1854107812d1dee232c79a4891932a224248fc3a9280123eea0f808f0052005c04986170782247c4af88fb112225f41d4809927ee3b32474c0c5018600a400b802711de1844305861712020f1c11588af120e0fa447483af043e0f4c854491f8a8a507c48f887111de512c41287d70242273248fc54510d6507c04780930c6e238444289870132091c76548e1a7463bdc4e6487590d6025404888e1281226ac493941f123e151c41287d712464dbc4e6855f0a7e155c0928874a6df50242a388250fae023c04884f5092a458c25a8119032a21d40bc940ea2c74f1c2c84f4d8c2e149a786c491078211f41d490f493572384a168875004a005ca0f8553025a3c32454c9ab286222a4a048875283e247c2a7892313bb1a6c9b748a9a83e22a24dbc6370aa226463678789286d22a64d5916310d650c4a0188a9136e27744be855126060d24a1c899093bb091c318808f004a005c049854f26da3b2c0be812d1e9926de8b189dd136d503631a92258d9e1e249bc49dd930e26ac8b19431280622a404a80910a9e18dca1c853f13ba503491248a9912222142a6889d26060d24a1c88a8a80726ac8b194310aa621ac4488099011e024c7658247280551661d787cf8f9e51563eb84b2a88715349ae54358fae1f3a9fbc247136d458e4d593f7283e458a9bcc20105b9458e9bc8095012250d42a2854722c614fc2a0882912ee157c24987db232d50d62c094350a16510aa1ad4350c62261aa21d149105650ce31b87f0a6f3160443a833326f14fde9fb9433288548962af9224a86726ac2a5863728654fde4d5886b0a96142ca2a87d7094e05dc0478025002e) (ReplayFast.packedGroup 6 0x39449e684c70256084440b85d322c138762488e5090af16bc31685c48e6f3c0c23e86fd10ae53742ca87ed0e6e05aa42bc3eb019602e4781849110ad37263dd883290af11f437e806510ae5374728485780ca11f47298e2919860fac37e92a31c7614bc1c28045098e215c6e48e1d29f319a4a7bc6dd06ee0c926e4c06700ca36e40d280691c0e074c11a80e529ee53e242bc065010e02246c18dc9038a062442b54f9851e016c928920f29520882a7bc06900ca381c14780671b72016c05983d108b2088c72687550dfe040429c8dc8a9e304ac895c33306493c0e6f1847d07d653c41fb8f030d8220cc3f78595019602e4248912aa9e716b42e1512b80ce05647e74f03a9e20fdc1f88f0308fa1bf4034802129f2273ca79912b29ee53ee2ea934ca257449c330912aa9f301a40108605269a53de46a94f5a9ea08dc11d90b70cda4252a7ad04d211608e43369068a9e70fdc1f580cb017201a42f08491216d53c637e94dd08fa1bf40358069225a42c433690df0472478446a54ef892244b2a75c78105c53c0e23e83eb019602e40358f0309223d9a781c47d07d60fc41fb94611ec653ac78191d91e793c0e0348f4900ce3c0c37e823711aa1b0441987ef02b21652a76d47d1e5553ae0348f490dfa175479e823711aa1b042a49190a9d306947eb54e79f66056481354e5a1fa538e1f890f4814706440514fe18baa476274bce971fc205f47554e9782fe05e474b503582b240d29d4c6912751538603580671f06055479454df8d2e1b8aa6ec51509fa26928f1c34123c5536e035806900ce1a0c343868b0c060c5c49554d98196008c21954d78192031ca6b547b80d2019470480671b761acc37586b10dde51a4a3d8e34a9af0dc41b154d586660c7aa67c1fd05b947868f086c0a98f531c6c68d6d02f6362aa63d4c71ae605f46e054c782fe05e46b85477840218d42e553ef8046005496cc5d10785378e1f586fd0a59249614e828f1c5e198c70a46fd80ca24946f186c90dfa4b649f783f507da38942649484a7df1b24a3a52d987d601ac0328023002a4b64a678e26a5b30fac0328023002a0fd41f694c6a56b527471346fd9bc61b24a3b806900ce007c00a948502321bf418681310672148449b947f10bb1e0c16f46fd8c2e031ca3b8de30d922494035806900ce019402d885d28fe246c814900b1ba63dfc817845305ce038c09e8141204a4b64818829d0dfa4fba8e2c5470b2100468e284ba8007004400192b4919718d446554d386620b3c1c054cf87ea0fec30883c521e1531ea638e24a94b01aca5294cb87ea0fec7b054a580d60194a4acd9b07da3662a42c06700ca5252a3bd4cb00ce378c36486c300d251dc189868b061a0ce4a3184f3124a032c06385210afe52144ae895912e6491c42688530f2a1fbc19591e702da21ec2ae853ca90b521403283f51c5951de6f186c9124a532ca52947707ea0fec03580671f6a43c40aa84c91eb551de6f194cb0a421b24347806b00ce0054010891b12b205043088fb50aaa533c19986dd0c16196c334821128ed533e4ae806710f607147bf54a59bc61b2403480651bfa378ca658521294a246ca678958a94b378c364806b00ca5294a67860b125653461e98e26a99f05046f186c900ce01946d854cb9e9a378aa5ad4b5117552a609e8139242d52761fa83fb21e151ee173892aa8e718f48bd406f80de485aa35c21128cb18f436e51a3824612ea6f1d46b1bc6468ca6580150042404c11b9465295151ae6f191a300ca3954a4e946b1bba185ca3f546b80ce01946dd91d328e6474c03480651c12019c6dd8015004251ac1088df5046a387c1ba8e3505ce07f44944de380ca468c492806900ce005401094d1293a378ca3d91d3299e36ec70494730c2208446fa82351c3e0dd433191b2a8f7533c0328ddd00d6391ca3d83d329a6182c4d854d38396182c4a254d180d6019472a83f52265533e035806707ea53367e58159207d532e30b88b8a99301a4033815d02ca3deaa63c61107893e2e26e8f8aa98b07f44a154c380d601a40328e032127412c11d9092a98301ac034806507e60ffc70154bfa97e257427b8992a97f13d42848958a97b07f44cb52e3a5c60b72a35c6070c2a51aaa5dc235046e387aa5cd44505b9521e43381c7207d51a603580651cae1784723477b8ef60b026f1c0cb018e15fa492c611124a51a40328015004208446f191a3295252e47288ddd290e08d43368e1ea973019c11b88c3290e16547c387eb02aa5142a54c06700ca528e7c98df502b2401a8d1c617296d378e00a80210422404c6f194a90a02230c0fe89aca02701a4033806520252496a51946900d2019c032831923462494809ce091f3a05648094ef580d2019c03294b91b5a058c77a54b980d201940ae81571b21378e034806700ca378a492d4b70c2a52a400a8021042201a40338501124a230c4d6814103fa3e2aa54c01500420844034806700ca22fc4cb81fd1bc7378c0ae8f8aa347528c18c91a3296e183ca54949ea96f52dc4c9851712b152de280850512b952d64c0821f1239526e06580c7293536fe035806700ca36dc6d58dbf1b5e52ce2f094b1846a23328d1d4a3063251a40338065002a00848d18dbb1ca251cc3368e1f046a51946fa51a3a8d2468ca57c0671f9e056482151a3a9460c64a348067295e)))) (q (q (ReplayFast.packedGroup 6 0x385c6ab4dbf87ee0fc41fa83eb004600546b1912725b21b726bbc00f136a040c160806b00ce36fc6bb83ff02ba3f226bbc06b07d644b41fd8d772241371613988169b7f0b04081806700d6533416083fd136a003c0818dbf0b3600846f08de329f63b346e2861111aa517445f4de380d6019c7814de18cda01ac033815d1f51371615b8239298536fe1f5806b22660ff46e291228583040c4da800f07d601ac03282c11b7e391c72283f91aee38da6dfc06507d636fc72883ed1aee38f26dfc06507d60fcc1f78d771c75361e42492549aef16642d4477980d601947138e2b07e638a21e8c15b1ba50b064da800f0206378c72783eb0b3601ac03282c107a2393442f8d8107de35fa1e8c06b00d2019401180150042385c1e1885f1b0235dc336866129f618146bd8d87296635d2160ce4f00d2019c03282c11b5a056c6e742c19c9e0fac0358065004600540108fbf078616fc1e88dd901b253ec3368def1c32074c01e823504c60a3c10282c10ea21de21e8c3eb002a008c1e1802129f619b433086051b7e13744ce808700ca016c1e885e11bc238846fc81a501b20a3c11a903784c648127dfc06700ca3efc6da815b1bad3efe032806b00ce0fbc6db815b1bb1393e065859b00ca008c662885f1b0a3efc71e8433087a393a7dfc06507d601a47048023002a00841e194fb0cda19843028df51c3e51a4a58485f8172005442f40a3817200540514e4d80d601946628cbf07de32f2721c235289538fe06480650042095c1278e3f1aea09646bc4e41a4620b7a71fc25b04c6379271cc25f1c15385e01180150d261a441e24de387d601ac0328e551c920fbc71f8dc58b461666011801509960f02081c9b5001e01946f181030b3a167c7168065198e49c425fc66729f9040e6f1800f00ca040c25f8e5307da3f1471f44bf801e26d46f1810307d6166425f83ed1b8938361f58fbe9b8b01947068dc51f8a3892706c06900ca3f147004dc59b8a371e2ee801f002a1b7436494f09b8b114c03380651b8a36d46eb81a51b8e383414a865b29b219a47208e390576385a6e3c0c9004218ec1274dc589923efa2eec01f002a17726c1c0c900ca007c00a8021291e04ac2648335049e38323a5c1d7052a022c0338065003e0054098812b0d26132436e8db5031653546e282e527b91cde06480b9003e005416a94fd0bbb1a4c09844bf9bc6019400789b5291e132471d84bf0b32019400f801502561cdc29c81890bba393239bc0cb004610cc2a045dd887a360a081cde300d601940818e4489d713ac2f241039bc601940358e270d9226d47248dd901ce019c6db81a500d2380c02d85731b8e1cdc4d289a90d2e49544158829229e1b9c371829b05ce115c398922d001a040c3ab881f0bba089a39bc0651bc601ac0338db7001e389c4da8e491bb2039c36485990e6e04ec721832500ca01ac0338db7034a01a47018cbf003e00541b388d5025605dc19981cf0dba1d2c334873b1c3223a40b78235247d390e0328de300d613cc6ec869b0d7620ac3c0806500d6019c9248db69b8f01ac032808d0112390c29c8dc69bc726d403580671bc60fec1f8903721b73f240ac903ca06f01ac033859d1f9a05648204de3801e378c4da50358d3651327e2c4c9291d3efe01180150781378e00f8015240201ac0338de307ea3c0e81a8fbe9bc7378c7e08159206d378e2ce8fc502b240ea4dacde31369387611b9070936b522c39b800f136a0fd41fb94ed1e0526d6a4587370dfa26e406580c700ce0194a608e551b76387486d89b1132615fc274947b0d7601ac034882b0fee26d43258602a1b70f4c4c94e1d87d6032c05c80651c7a0fb470e4f0387e20fd40349127215a19b478190da91ef0cd447b548b9bc601ac032948b2982391aa45d48b07d6032c05c806b298244841fd94eea9171cdc37e89b92916003aa76c069004253eca7a88c2a9831cdc37e94c11371522ea4594c18a06264aa45c3eb019602e42488023002a0f0426490af00d601940108e471b3b53ec6ce8f06a15f01ac03490b1298242ba783d08307fe4202007c00f1b4701ac0328d9b00ce3c040ac8f2890bf4fc497c400f801e1cdc1f5885f28c2368a781c2391185368e1f883f51ec6368c7f08f3c9b4701a47a48d9d846e230a42fc00f07ee0fd4033885f29da019c2ce8f0502b23cb242fc06703b3522c783400f80ca368c1f5800f0dfa52dc2968da0801f01940348d9100ce36246ca805b1b1a06940ad8da10b3a367ca52845307da039c364800f07a6138c27481d91e06217c04680891b3a14e46c54f0380ca01a46c8829d051e36943318d9290bf0694928920f10bd07660328da11b2a1b240348d9103a607641748d8f0fea20a42ea85c70d76271242fc141044d0ba60ec8706801f01940348d9100ce362402d885f134a0ba4781829b05ce48b439887af001e040c1ef85e30bbe540a781c0651e063692174c5e1053a48b43d783df001e0e3c1c6873105d2540e35d95018e0e20a2a7fcda107e6367a781cd9706be1bc44d449b5874616ac2e689ad136a18b42e1473787d6032c05c80650b0211f478187370922367a39bc5811e0611f41f5806b00ca1cdca308e44a9fb007c00a86dd066604aaa6ec21f11a91cde37e94dd0e6d4a8e3c28765047d1cde23e8f030e6e0fac032801f002a0084a308cc31be6) (q (ReplayFast.packedGroup 6 0x98c04d48f1817200540534073801e01cc478811929c123c6007815f00e5217e1a08d86902f11f44464737818e007c0c681748e4708dc83144c7802a4baa081c0c901724c9c16a40a3804600542ac83c080e70194035800f00ce36dc0a98dd8807f1a1c269403d8d763724201400f87d6032c05c800f092201cc6ce806b00ca00f47138e2507da38a201ec103062a003e0398d9d0206003c0358065102e00f401f8dd900ca375c0328723014619b46e840a380ca019c6d484e71b1a117c6c18d7f051e1cdc36e84c7014638fc9f58cfa8e6f157c478472387da01946ed43df810e0a3c06d872e807f00f40399492807b205c0398d9d0206003c0358065035200f465c8e271c4a117c1f683851c52167c01f83df10be35f21efc06500b6021c06c89250e5d00fe032806b1c4e019c6d884e708be1ecc1ef85e10cc238ba01ec81700e63674081800f019201ac032805b004235fc6c1803d1c6e366c3648d991b0200fc6d186d91c9e131c75587371bde05dca6a8e19049e0b9411a87231c1d368e2af92f90b4936662af885f0b49028e72780a2807b040c007855f1b3a01cc6c188f10079360e00f80150b3e15642ad812d1b05362e03380651b6a0fb46dc403d9b3a01cc0818d7f001e205c01e86dc9b070194a528d9e9aff019400f80150d2604c465448f18dae199c2d2474b80ce01946558db507da36e42cf92f8807b019c032803d1b123aac364912a807b00f436d86d50db2005401086c9041645ec192403d89ce157c36d85a508be02e400a93f10db61694364803d0cda032403280211b26379c6bd8e4f11e2093c71c403d8db61b6403280e5051e38fc67d8d991afe37b46c1803d0e9533ee063806500b6007c1c288f1066a3aac0ba8d8f1ada362c0e98045010e52a49ee481780e63674081800f00d601a403380651966380c6fe8dad1b22380427383ed1c0e167c40b86d91c9e131c051873711e238fc6fd481780ca01a465992f880e701ac034806700e6205c7cd81592019205e6d1803900e6040c6d288171bc6167c67d8dc71d0d3aae00f801502553a1e033806b02b23ed26e3c59f00d6019c6e381591e0133ee064806b00b6007c00a80211e5240a467d86c9098e1b748018e4f046e04ac051873702ee5354755901f049e0b9439190169bc7032c40b80b92581205e6d183fb00e6019c03590da898f1b2400f8015004204c41928817098e45ea6d2cda51b460fec6ce806b0cce53926d2c103001e0fac36486670dae157c2d2852c9b4736740398de2897f20c4360407387d6003c0818d9d07e20fd46d18da50d9214ac26385dd08be01a4033807500e63bfc7e08f990cc212fc42f8fc71f023a1c14e85e103520c7c04382e504493bfe03a8f07001d36961f88d9d00ce539a6d1c0671dfe05647934d9d87d6008c00a83c31b4636743028075295622fa6cec1031b3a1b241f5852d002a008c03283c1099213146d1800f0abe019c6c484e71b4a16927b0c06700ca06a40d88da89e07032405c932726760b5277dc2472289368e0818fc51b4536761f58023002a0f0408184c91e46019c77d806502b236524dac023002a13141e047798ef2389c1fe90f08ef30fdc1f78e2482071de41f58023003e0054081855b0ab20f046ce81331369371634d86be9b3b007c00a813300d601946ce8d9b07fa3d826cec3f707de3662081cecd020526d603580651b423da41f88f648583071c2cb41038ef2003c0358021136a37141608103215e3c0c896903f07f6162c6ce91209e070fac0358067297e0ff41ff911f1f92132c26d8974858337141f58065058252fc1fb83f309b20fbc4ba84cb1c750b06034806700420b041f883f5224e42dc7e794fb09ce422c11b88be9b8b007c00a855b0ab204b23bcc00f0abe1de46e28f031f523efc2d082c09f7f157c1f585a1296d3ea603580650abe019c7228e471b6e161c26d85a113253c0e03580671f5242bc7df83ff1f92437426d8f029f7f01ac03394cc9f530fdc1fa94ae9e0708e445f4dc59b8a3b361f594609b8b003c6dfc55f0b45369603280691b2201ac6cd8023002a19841e18da50c0a36fa3bcc7790cda26d603589b51b8a3da41ff8f669b8b0fdc1fa8f6c936b01ac03294ff1b351de6007855f00ca00844da8ecd0ef216846e28f0302060b0426c83f3132616246ed4f0380d2019c78183f707ea3f3ca7a8f0789ce22fa781c377019202e403590af1e0e08dc16a88bf116a230c19a84fd290d3b362af83eb019602e42d184909b7f17844ce477980d61de46df83f71c9b0fd48834dbfa1fe35de1ff90fc936b0fac03593251c2e3934336859907ea0fc41fb91268b33356c1fd8d508583019c0328ddd1ca236ec2c584e71325040e2af806b00ce01946ec8e4727d236dc26d8992801f0fac00789b502060b046bb83f507e20fdc2cc8dbf1d1319b42d445998b3244a42cd91269b7f26d408185a902060b046bb83f707e2019c6df903902b23f0a6f0c1d7107d36fe0078103058235dc1fb8dbf00d2019c0108de11f5a3e74a7d82391f26393c0518e8904c622aa727c01f002a0cd40954de182060b046bb83f71bc205648114de182060b046bb83f72026040c1608d7704723782710c63504020b8c2e5d4450b9537861fb83eb004600541e186610c0a23342f08159208d36fe1f583f107ee378497c8dbe9bc3) (ReplayFast.packedGroup 6 0x18ec31c80a7009e01440238811011a37c479d815f20091dce00086d70ee602fc0778433005e00741c9839f0a7a18ec3b780ab0312134c31c82130f7d1dce36b863b2682029c00d801d00a21dcc21980d108ca093c3dfc6d70c56022c31c87bf1022417482c85a51ffa162c4d783af12f5204670281fd03ee23fa3dfc08d010e112c3df87c7a46e2182005c6d70c560234043808b00151dce02793988edf02f405f824f005e10ca000c6d70c560234043808b0002002e484863913860804135876f0ee646743e3844b07460ebc4c2849d1d5d000631580870116000400588c903de1b3c9b88810919319a4045808d20ae021c76886390c7642fc6cd80eb1191366e043808b011a3b4405380471193384411d8e04801718ec00588ad817a0942005c63b102e000431c800b0cd20834043808d1d7a366c31c8edd046a38123d6c477055a034a005c8170c7218ac053801b008e0144027824f05420234043808b00161eb446488ad1cfa3816464820111591eb63d68df1047241923d6c235046e386a005cf47201e057c70240018c7218ec31580ad001600040598089011a021c045846f086600bc00e8393073214e410982531d1e3f9c7f88ff3014e4a649da80eb1fee3fb46e183ed047601dc38987ad07b63bfe2d8938e9d9b11cc20348e7a33e0b7a408c6d70c560234043863b0c7223fc9b1880d102220b43e3844b07460ebc1d588ed11ce1274266852111e6453448749098c762422763c20104d53abe2698eab82320b8a74dc51d0b413a1e9b1820126e2204a73ec26b271a4d8a721c123285538fe28f86ca9c730d449914e1783f218d44e84e0f854608c2706c23f13a21fdc3b04dfb805600641084dd585e608ba6dac1db045d36760708002800b03bc05440038006001240ac1d71029362e02a81329b07360c7578fe49aff15642674d7d8d4a1a6c3508ca287a31ccc6d8873307a135ce60481251471226609288989ae30ebc62d4d6f83a60a6c1104cfb81d64b6a679c5d503ba083a4dac07515f926ae2a98993893a14f24bcc1b9026924962dd803091ef1a5c6fd488d8be64dba40bc1e323251c8e84982390e451d3e1b0933706b51d2e3a581f703fa28223a5c9e5040227ca39bc55b26bd1c9e199837a8dff1a0433d868723d615b6151822c898f13ec2808507189d0f7e078945a862b020403f80bf003a0f8215fc6330b8505a634c85ad13561af207dc0fb12f213fc4ba40fb8a1613e44c940d98c66456a051d5010d7901ce2f0940e801f019c05180fb00e6003c06c83f70207057c7c340d980ce01946dd80af82c236a2051c06700ca03ec03980a3015e03646d483eb019602e4011801507e205a4248874f06290366007815f00ca03ec0338cab015e028c03983eb1d9a0c546dc89b508fa4c946d7806500ce01a46d683eb004600541e185d51b5608d446140af814603ec03983eb019602e405783a307e212446c540af8146019c03280fb00e6003c1f580cb017202bc6d48db501b212446dc40d980ca03ec0338d7d001e11f47f08dab01b236bc0818d6f0e6e23c46d3833502f22232081c47d001e05fc13188f7102d036636d86d50db2019c0328f03020635bc19a817f111902be033811907ea3b341ef40a381f635f4039800f014602bc06c416980ce385c67940af87e200d42ce83eb02d2057c0578067018e01a400f8f811ef63e2467d86c90cda3f840d68e7d1efa3de47b9823902ea05dc15f416987e200d42ce806707d601a402d815f1f023dec7c48cfb0cda117c73e8f7d010e035c14787270e3e3f847bc811f12490366051806700ca03ec0398cab02d2371c6ce8d711ade019c03280fb014601cc2ce8dbd1ec2117c6d4800f007603640bf806500ce01a46d6805b0cda36bc14787270e3e249404d8dab04ae131a0b4c3eb0db24fbc3a540a381f615b4033806500e60c540518fe11b55028e03380fb00ca15b46dc83eb1afa01cc18a8e1701461b2400794f91b5e03a422980691b5a13cc02d804103a608d446a8859117e0a3c1e983cb0d36512c11186bb0eaa20a441986ff0fb61ce407f8169035213b22b6c07301f6019c007811907ea0f7ea3e8f84862b019c6c583f107ea3f0207dc0fb1afe003c6be8119062a1b241f5852b079b15649cc40fb801e054c6bf800f00e635f41e683eb1c2e03ec08c80cb017201940aa8ddb27de33ec3368d731ba24fac248806500d2373c147808700b616046e3859d291206c422f84e707be1cc43f282e505ce15b46ea86df29ad37ee8fd86e2879b003c0a983cc9bc7074c72143cd87d635fc6be83cd240d1d3e1e083c3098a174436e43cd879a01cc1f580a307ea385c05c8065004600546b983c3014e48842e89160879b01cc6bf800f01f635f401d8e0d098a0fac01180150d920f0c2e885bf010e0fd41f58e1700d201946e785d529ee37346e881d3051e08d413182050e9e487437d83cd0445375e8ed86c09b934f1c2cb4dc78b3e1b726d2c20b0bad368e349868f0a4935c60448087011603240638065003e00846ce8d711af2093c19a81749b3b02e400a93f099f7385c67d4d9b810e02347634d99917604944334d8382fe05e474d4d7f801e0554007815700ca003c0a98ddc9afb003c08c948499f74fbc06580b9002a12449f880a30db90afe0e9828f057e24941b387210eae0884172831e924b))) (q (ReplayFast.packedGroup 6 0xbc00e85b51b49562623784712949561e29684ccab0b14045a555838a0e146c609419d8122023c0ce55818d7e55fe34e869b16dd55f62a48000aaf70ce437b55798d361a745cc55778f1255d62a486ceaae70e4c2195571a37e0b7aab7c697289955b6317863716d155ae27f85151839530628b94c0aad315246f855678c5e18dc5b3555f8926557aab2c63925dd558e08c944caac3158c27f88f6aabf40e4269555d83be082aaadc1f705b955660b48b60aaaf158c8f355559ec21b0206cc5ad01b1554e0e28180aaa31a5caa7c6330a924d72aa6d44513a154ee100953aaa9708040fe8a84a6e3047c0e19370aa93184c29655478c1a14b22ddc6b50b761a32aa2c0ed0cdd550e10081fd1519550603a816aaa7f04648dd553d8d321a6c63d553b8fe654ae8ce87f905c254ac2e45539823e239c0c25537a2b21aeaa9ac555093a13349cf83932a67015c1e14fbf9f7e517aa34c63928d154c65ab81f715d153562d894d4aa5f2ca42818b42aa5b07dc57054f18c5a53c2a95c3a30232134aa94d44705c5549e2a8854914c554862a49520aa4b04649cf4a278a92154451355238aa227c2a90c55114b9547e2a4855114c954762a48c86aa37155424e951980b20154269551789fe310a9f7c63927dd54560fb8268a6d318ec9b451dba3b61af2a89c63f056e19ba9edc62d27b6245aa88c5491d61543e3fd8e16aa1b18d43f8550b875a2324a2ad4550ff9542610081fd14f9541e1d794008f4b1fe43d255058d324d72a80c6410d3e1b8aa7fc3af2735456e0fc915aa9f713e463654f98246242a7a0c6330fe13ce67988f410bc23ce2a7bc50b174953c63188b1aa9df07dc56554eda84612eaa72c12512be2042a70c1fd151d535e00d9260a9ab0f4c28186bf1062201c2f254cd8d4e1c1a75ec5b10c823af2a61c1fd150153060e58dc8a97f508c0595425892a5092a59c4f90a1e304aa58c201295f4a2c8a454aba7620b8aa54d4231c85529635586f2a927524c3c282dca92716bc3fd85c4a9171a9c92f5469a7de51a2a43c54d28b93a1e2d78e86a5770144055439f873e4aeaa3dc201265551a69f88432a8c318bc758545d8c5a51729f7c02f003a4fba9f8c0d1017e4fc2a2fc5b10c821892a2ec3af289716bca09444b8132112aa24c2012863026413554198c6618dc5ad540f8d0614f29f8c2d51db14fbe1d083931b494fae2eb861307814fa628593e3824a242a9f0c00f12354f762a685510a9229129ecc55114994f1e2a88a22a783071c913495f92be1ffa9d1c5af271f0ebc15f538d88ca1682485c90b28993dce7b98a2aa70b08d41b5537f8d2e1a6c52d5371868621729b3c12523754d8e34d8be4a6bf1a6435e53558d32390276cc4651db14cee0fe89d0a66f1a5c319925ea64b049472052eb88ca10ca96dc6b30ded4b6609282de9dff18bc77f52c1a74612ea806d00d19094aa6092890b250f18bc9ae523f8c66458a903c63326b948062b19162a3f718bc3f84397872e21528c9c1fd22a316bc316912ba2ea1712894c2b30cdd448e9b38860a1bb3d8435f50db812a451c26684cf0726049c01850cb838a28a2385c7970d2e1c2a864c80d0ff2245a85fc4f326fd42be084812aa1270cec75a5065801e25ca82ec00f12d924de0078936935f1a6c4d75059836e0d8282bc02d003a04c281cc11905bd407e09182dea02f4a1c35f500f8c5a4d52806c4f518e540161928d08a0071a8c1a186e4814716c434c80a29ffb0d0492a8ff1a3520ca27f3c7d70ff93f9635886029d673acc4274fe189f2143c60c4fc989f231a27e3c50b26b93f160f785d69f834a2c3604fbf8d2e4e144064fa9838e061a7ccc6c91ba53e069f08d949ee7087c1774f61a9d620aa7a3c6ab265d3cee0fe8af89e0f4ec41b74eb9892a3ae2781d3e31c553c0600e82109dbb19e436e4ed988e219ba386c4950e193b0e16682889d7f0cbc8de82dc9093212435f4ebd87a6179275dc6030c1e0f8275cc1250e1b1a6c3864eb5928e4522759c82d24a93ac63f892669d5f14242858c2c9d0f1a5c8ad4e7d824a39f243dc00f10f539f64bb84ba9c37003c4aa4e118d561bda702c10902653406284850b09ea306a4e6c9cd0b0e16346804df18d2e4d726ead25d0d81366e34d935c939b33fc2c58d6893870c746a549af89fe4d724c2c1c71b910aee14682ba91231544448497b8d464542491c6d12831242676c8eb89073038441c48ff8a8e517a464c62d124522b607793c08e13039c384483781ca20da417c45d105d205e2ac944883cb07946ea48118c5a4f623dfc1bb25511dbe08794308dff0d0c8e640b38a8e2732056c0ef27e1000e2f786fe800300040018087011a18ec31c80ad041a3af2056c6390c762042005c433093a0e4c26940038c760004043808b0c72000c05f876f086600bc00e80ac8007000c0008087011618ec31c820d001502b6109800b90223aca001c63b0db21b5c368800b25f2000a005c01b003a093c06884328007002c001862b011a022c3958eff0305000e31d8003005e10cc0688250800718ec40b8639000202b405980b1010e093c10980d1055a0a84219839910223afc75d8ec31aea3ac475a83f50bc208e400147738bc2000a000c0010ee61efc07786d70b4a002c31d862b011a021c0458639115a432c86490190b1623e474389ae8f7f) (q (ReplayFast.packedGroup 6 0x5b1e123965ead8b1ad4b52868cad270d04b4956c38c5e3182b60c63704d954166088c39186a309c2a386312a0a30eaaffc1f72bfd5afe551833b156953062a494c0ad7b07dc75f432d8682563c3d0832cad0b0d241a08a90a8df217cb424e159c2a37a4a379048ab071464ac156bb893a5982b5ccae915be2b148a08af6ad6f556c55356b583ee08f2b59c34117ad5ac618996af82261a32b46c0bd01760d82b41d6a70cdd55a60fb824715f1098692a8eb310be20acb4696830f020b741309568acff091c652565b84ae1b0441987ef237254c29d9c0532cb64eccb3f51af96662a3c5b291af16995ab60c686dcad532d2c2b18b548dd31ba447b56a585ae5a92b29c0690192594ab3fd65b2bce18e4b54866eabcf014c94c5153968259fc24a8b4c8dd3217c37448a9a2a62daa21bd6ab086e1ba442f8b670c822d8a374d5e7163d10de47b8b6716c61ba45aa95670b621a7c21b88a8ad572d5c5b58b652ada1524a8256a9acb6014c05396a7817a02fc32c567f96d62da40518b649c2b59fc70a56a585b200c2b51c46909210aee0d482baad43003c45c569f856208b2b45cc11184e30e42a388538c5e211a374c6e30dd21a7c1a08bfa886f214c3f7914f0a92163c21b883aacaf5a2cb2b8c02ad3b2f7c5f08be30c5e3efab2dd65b2d371574b4cc33527515a5e2ae849d0a8206249cf569583965a462a49690a91b38b4a468fbaad270d245bb569188fa165ab2dc3350c721a4436e86470ab6064cb2d56499a025922b47d0a120e608dc715568d97d619045f4568b98062fbc6008549250d49e61a086e724f20cb2b44c1bb06c15a1e248866ead0b23dc6c3834916ea19045b951f1ad062ffc5f68bfb2a02152431791f0ad0749544158795065d5a062a3936cacff08ec11a8dfcacfb263c27a89a8ac6758d4b1956798aba451c0188127099d59de945937a98a359e4b3b8c50acf71a2c18756799876318c2848c92acef143c2858c26aceb0d048fe5673a1da43541b4902cace30d0419455c58a1a571270ad09128de3852b37c2db072959b602b8130acd71e3c42756698d5e598ab33c55b25dd5996085810d0d19598e16c830eacc3155c29d565f85ba0d0497f47838f060b72b2ecfc11925596e2928d01064a5922b23c47d2c8d596616e8789106a54f2b2bc69917f95956573821f1915594e03380c706c20c32b28c09f0335593e34d8adeab170c94ac5553d8d7a4954a9e564d8d3231eab25c34106bd510e5538aa909f2510ab24ce2b205a057c7af56478752142489356458ab61b72759ceb329bd590e04f8284ac830d0c8fe563dac821444b1e5641988e1414608563fac821444b1f5641979a14145de5633ac662f5ab1ac5132c6958fe27d8bbeac7b13ec60e563b802a008c032806b078e10aab1cc4a3086558de1009528ac5b144cb1656358a0e2f32b12d6250a2213ec60d563389f62f8a8a9d153166558c6283851b164d42fe34e90beac5f144c2838b34ac5b141c621562bac56143c27c8b26ac572cd42818b249fc33f846068503188558a65de85031799589e1d6944aac4b31142828c0eac472cfc27d8b4aac43172c16e561f8b5e23bab0ec2012519586e00788e4ac331a7c63c5357a6ae1502846c20116c5422682d90890c424232312c5af0c49585e6f48f9102b24002b0ac1411f71530e10094c291970eac46554b9840252e27d9c6c91f65584e2bb86f8ac23156c49686f28e23157c388560f8a9a3122b06c55d099d582e2838c64ac0b58149ea56098232133a8e4c789106a4722b03d19b07015816279953f099d580e10094938c5a524a492c5b912494bce02c92f28e9b1f343a6515b8b5e18b48ad48498d2e212225fc4bf0b894b8e2b18d86a17f080431a92e30926080434e82dd0f0a1e243fd88350b9242fc35f54b9a9722042b00c1cb02823dfaaffc0751bd1456631691588edb1db43d155fd8c6a18b45b355fb8396489aafcc54d13b912fe3fd84bea1934324af255f781d20a4c90255f58d3a540aaf9c6a90f9d541e24a943b8c5a541a8acc6bb22b250eaaf8c1cb1bba05547c354e184025382a59c3af09ea52ca407c6a9101d57be3348380abdb1eec3fe4397872e491aaf5c6ff237f46fc16e55e9812e066aaf3c641163957962d78626abc707f4a4955e1aabe207aaefd1cb2bbb4ec416f55db85c657663c08734a88f11f489f47e5a88e0b72009c7e50025575e8ce82dd2bab07dc55e55d3824646eaae8c141168950663179418ab9f2e3c0a08c3eab9b0e741f455cb8332066cae4c04f0261571e09194ecab8b145c2808c04ab87144427d8c12ab83033c24855bf82260532adec1cb22c54e062849381231556ee00d802b0261419e0fb82b920cd56e62af83391c21530623e94c0a3eb01648fa83c0ab6f1a7c60b54a9824652a2adac4930a8156ce05f857eab6311bc21955af8752462aad6c1f71f8156ae41888070bcd56a60b68198ab4f144ca7c55a58abe1bdaad1c1cb06dd568634e925e967b18dc3178b3cab3f006c01783c0ab3b1524603559b8c5e18dc5a955998c5e3132acbc69d0d322e42acac1f7108d314662885151821564e28c8c50ab231a74175558f85720daaa59c49528013406a598d010a32131c62254b3ab2252ccac75591987a313c2818c06ab1f309427b8c6aab1b1a5c34e8699176d562e0a5830c9b4b) (ReplayFast.packedGroup 6 0x4dec41587812dda1534b5b5135962a2c4c2a6918b162d0986130956d226a45dc5b55135aada44d28bbcc9315fa07dc82c51358d82375441585490f0254c286ccc9315fa07dc89a50598a92211a153c3b7093e134a130c60504c20a9c2ab917684c30a9c6d2855703220984402913904ca24269d9905884cb0d0424e82650a8205b493b854921b109962ea957301a2033cb7583611212099286cc3412b1e4312130c2a7074636942ab91f5093a5aec2a0855f02da217c9bd88310f72098486c526384b20ca2823d37b10561e041a0904705b947d66d2863927e255ca132c3412cbe0994b3987a284cb0dac19482650f3a55d2833c47d20cd44e65908bed086e44d616e86372aed445e31b87f2a1cb091419450d996262c7458c9141162d43361a0911a900b2c845468b6316ce0d0434f85b10c821b94426884f10aa1e0440287a905ba4e142f350c595f20d049815059ad8e323a21bc1f715650a9e1538da52ace42ec3678775086e300c5b58afd2cfe0ae4a8a50338682563a21bd059054e3694ab390bb0c0a155c31c84370d0e40cc2eb90c183de211a819d1f5218110de21b9567217620ec91b96610a82157c0b690332d024e5a860cda5054e181421b81910b9a416c12985251d82198c21b90bb2ace4854b7593c9108e55a4292857f219a431285dc54d0a92313a82dc6392dc541666d29468a0a75bac3374437ad5210da7e2c16d02320652493d0bb124e414a76fd0e721f21b8487d4ed5812a5b92760cec121823b7c12f90689d833b0412c82631da93b06760825b20b53ba61a0832a854f181415396ab2a0a3f142af8ee89f8b1b0441587812cb53ba630286c1054e5aacb5c88310f7220ac3c096610d0e3ba40f7928a9dd318e489c85d6854f5ae46d28605054e155c0c8863902ee3f1442f855f2cc214fc29284a307ca3ba431f96749dd3217c36088350f5219bc87290590dc20db488b90d91dd244540d480e50526018c9f6871d24c64a327e2c6972d723694360882b0f02181415381910c7244d431f88f70abe5984292868709465bd436696d71f8a47d41e0801b009a510c129969f03ee52bcac3905aadaf2c542a38b18a26b5ae415385570c7219bcae091350bfe14fa89ac2a70c7219bc6d2860502da40cc89a9059ad1a4c6482c51358abe149489a4fc59f8a0b7289ac3252dad445e89a86e1222d5ae6153965d8c723b64b7b565783de3f02a98d53105b94c6e025807e9ddb05c4b77456d816e030c16a42a78ada3694b7596f70c0a0a9c98d82b7032218e4360882b106220d43c087b90f520dac77696ab2a0a595c2af965bacb60b72b2bd6ab2cc21a1c29291390bae07bcb2e51398746556cb5c4eed90be1b842928eed227210e489a546f854209422b6cda52dd648542ab96f70ada15fc29f456d9b4a5bacb7b93c90c0a0a9cb2b946f242a05b40b990330abe598434384a30ada07bc946456d8c724fac00d856d2b155bde9f78432a8df51bc2af96f6add70344b7556f7863a1494b6b56f5acae37c459e959b121604640ca816d2066158c5f08631162d5bce1238328ade3013403f55c181765702b77c0f701a548560669214a7935a349e4531b81ea4c6a153d6a7054d5bb631b8df0add702fc16a56e9817a0344b4356e7848e3afa9a8c02b26a15b961c98030adc7006c01793eaadc3040c7968da102b23c12b6fc2cf0511040eb6c81031b755b660a981551bb95ab619094d2ad3b19842d456738f2a0ca28dfd1bf0dc9586616792d585024b541be5587a0d237d441c904ca7672d540fb8ae6a6af0ccc9d441918322369619986390d2251e20c8cda5032147c634385d685771574ac341918d220aec31c8191267145de24e958683230aec2ae93b3032214b426a511d9c56435411c90a0a1c7156c2d142bb857636969d986390d225b642eb85b52c8a06346d250cf8a56168a853cd7d2c31411e92a88350f523efe1b582591ff93696343855b26ae14f2196c2af04590aee6808da522c24ecc30282bb06593dc615986588577014410581db251207bc2ab86472532029c05d80bf01da5a34b53843307c61494b2e857f0a7e05b40c48fbf20660aec8238f7102be395a819d1f1086d3efe87182bb0682447215dc6e108c640cc86c9115218a429c15d9116865b4ecc30291611b4a18e434885d70b6e433c34385572d5a45dcb30853d013a10b4219817101a20b541b0832d0a4a59ccb4e85632b362fac5f68fbf17d159ce1929672ad5b155cad896ac865b10dc0b6832d23e15b7623983e2a3e347c4130824717fd0cb642f9567065a5a06ab4926c865b0cb4568968115cd433e34385572ada5b74219846f08ca14f40b690cf0d8220ac292965d0fe21524a9856dd8aae5ab6b568540a19f55b4649967f0a924db2866d0cf0dc24332b3fd67f16d54e463519390adb70cec5dd56d980a2458430286392532029c0769682ad9f0d041b6511bad9e563a6d2d161276618e46d250e3a08a446c1b490e2adab155cb6a56d7a1da4424370910aadab12940b991772d1756c42a051778aae598429e843302e645dab2ed65d2d163f04631517d85ba45f49c851618d2218e42ab9160a1cb411c872836906bd5b4e0b8853cad17591cb4556d186821e0ab67d43d0f455b360078e1511715b2e5bd8b7f0a162e1aa08c69728224deab64cac308fa2b9a9d9c6052765))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc34a8f9b0d7e20a43c587db09de412c17785df2be9412e34a84ff0d661afc41487db09de0f4c48d87070b5a184c4944f9b8d661ac42af806b00d2019c24a84df1f3636f4a5a4fd38bc223da7ddc06705ce3eea037c06f043a3f4c3598933134a56744c48067003e005409885290282048c7824fd3918601bc10e89e12ce6032c063857f1312151c4d2959d00d601a40338fd321723f44899904b109a1f4c721504b8d2a1b9c37182e70bc224cc35a89ce9fa701bc294821d9186007c00a86fd043a3ebe3638131290937de007821a843b1aac357964d0d5a01a400f8015043a25d4a4f81310a1a048c7a5421d80d2019c2b1821d2cfa274c8f488da80df01bca4d8dbd8d0615544b6d4d90a75087603580690ac6139c26d89d311b6087c858421b92b2158c4b9406f8196031c0348067134a37dc0378f972b5e15fc3598141126501be6fb88d5001e25b40338065002a00840378db11b7a08dc4998f91043e084430489ce80df269443188c30196031c035806500b6050409d813f12661ad4a3189cf0afe59cc10d821d1c5a01bc8804df791aa003c4b689a510c6230c06580c700d6019402d801500423ebc3068613139e271410881fd1fa6087c10d821d12661acc2bf9673027604fc842806f1bed3f4e06580c700d601a482584e7209e15fc359832080e315748ca406f87aa0f5c038806e9f5f0c846dec8c30196031c035806900ce019435a86b3139e15fcb398f9f1b7a3f342f082391fa6198c7d7489f9186019c00f8015113e04ac0e2811f1de159ce4f085631349596e063801f0dba0ccc0ba564d9242158c49a56298642521225dc54f097557960a9836cab5f01ac034909b09ce428a9a1c6890d020c4a4dcc7810e0e1fc42a2955e935b37f42f08e268df700dc37d934292bb107426947158e2a01da461c8c3135a26e4007861712b926c619d82ea935b003c4ae8613135a56bc4d892cf8b5a1a6431992ceabbb20ac3e99188ab5f003c306895c807f00fc2eb559d81f6262427a89b89adf1804b4f475b83a61d6c6b746258c5a1892783c62d2bc9245e3168916920b155448248418bc2210403949839e0e0b7a166c58f13061b9a163c2cd058e034a497c92f26c155de02b918702594d5635586f3056638425d9c52b1a9524be2448661125d2636024807c926314742d1492f973e121c498892f091e55dc5dc95870b3a167c29586f9131a1a4c19c93f117662dd48a69355106a2c343d4958f153d561e2a995858ae6168aabbc48f0d5646cca5293f10b3a4f4232bc6b10cae1bd2abac24504fd55ae2a695aeaad3466cb0386d90cdd54c602b83c0aa2b15e42d253558c761b7419a8a1d023e4d524a3c9470d79541608f944ca6eb19449ba5129854a44a2a4bc577265d4fc61aa835301a54f26aee96cea767071c2a58590a70b3d7c71581551f714e061448287058e0952761c09f1d854d26048808f03354cb604880950a8149e62a39380a463442427390fea37f03ac053517798fe30ec27b8c62a2a7057c0a98dae92b7141c28d895aa14f1a5c853513f86664d2289dc54d2b3944e62a489aea26b0cec3c150d98aba4ea20c8d161032143160cf819b02124f326bed6db180524262db905a915335f4b26485f85a25a0a402c28705120b2412a42658ac644fa0c8c605032109861a091be83231a4431c8da50aae09842798191100a0994b12826084cb36940c8826109e6155c31c869104ca2016b229469093a4e7c0c5854084cb0994b1e826084cb064413084f30aae18e434882652c8a12749cf890503160edcb4589aa8dd3091c13442658322098427985571b4a09946df885e84cb58a427c850f177d0646130819111524364ab58c8d2a621a64918419184c213cc2ab8191120a34020c8cda50aae06443749139100a242413290c49f7f157c3734733ab0a2d52374d58304c3181413044438e66374ca4b8d9484c30984ab685571b4a51a489a86e91f7e4f246d282612ada1ba4a3491350aae064421b83a308853efe5b28a8f16662d34360915307a620c421b87b90746100e03a84028dd3300c5b58afd2cfe0ae40fb932d2ab509867df85571b4a51a489a8261074610de24e85410316134a130cda504c251a489a8fbf0aae06443748805093a5aec2a0855f214e05b40c582a7086e0d0489d956924f13f16123955b1e1b3c3431346e99b4a51a47df81910d2e4dec414914f0dd25aec2af930b0dce0d049f846e98dd2157cb5d4fbf9b4a06447df8fc5270a4eca7e2d37b10561e547e2904722ed3f167e295049f7f36947df8805270b4e14862c34122362b442a690c4aa0b2c541d48b12a26b1a4431c964504c13efe2ab8da528d21a5c35f88350f5220ac3c08fbf0d2e1afc41587d30f2a1ba489a855f0a7e46be0b68ee89f8b49cc7e28ee888870edc1de83e5235e18dc36088310f7220ac3c082dd0fe207dc57b8ac508862b7a8d7c32500fe46baa21c3d318fd4f26360882b0f0218dc6ea854d2ab62b4a21bc3e517922fec21b863705ba1e143c487b90d9e110c5f1513b85ba1dfc8a792390dce05b42af89aa888744ec1e9844327914fc634b86bf10621ee4415878105ba07dc5578aa50c6e2aa41928df122760f4c2218ee2a7930c9477153b3967e0ea4598511b83ee446a9c2cbd7086e18dc2a688469f7f45dc1a08fbf05b947d612c836aa2ef) (ReplayFast.packedGroup 6 0x225c08c81fd0aba26fc1dc84d28b07236c4e982dd03fa18244e5422381b2165437184f31186371441587810d361ae406580c70afe14a4296822311b6513416e955b09c204640f781fd122622944e5855d077218f48f88582844713cc6e2882910561e0434d806b00ce158c47b863f0bb617841118fcd02aa0b7a3d8c06f01b2165437187b10439176e035806900ce42cc7cf85db09c61c1a3d8c59505ca4a0210ec4f311863714414914f001e1ae406580c70afe24ac10e89730a5212743d8492b89e6230c007869b0d72032c063857f00d2019c495893512e614a4189868b289a138408c88a50aba160a495cdc51052453c007806b00d2019c2b192472202428c19c8fd3061a24ac306891a843b01a42b1821d248d1b8e2ca80d909e61b8c08c956f13511b8e06c86e30b29263e3f791d68dc7003c4ac89a90d2e230c35c84f30a5212742aa84d30772553c4cb459581b2230c2ca89a50dfa1b8c6fb8981803e005429081309207183ca4f45958b2a1b8e06c80cb018e15fc46186e32ce60766033948903b205540af8f8891d7230c033894b2912072c79781551f111b8e36494848b2b0364461801f002a04c42ca96730a4237da2cac1190196031c2bf806f118601ac03480670dfa2784350859511d624cc16f877f229e491c37183390c7e0c5c3448603139e54044eb48eb85ca0c82470c6a11fba491a2cac0670b2a2384499459593c201a4033830d067255c4923421b82da0caa06cc21b0196031c2bf88c300d6019c2ca80d911d6240c2ca80d90d2e086c9cf897512db048ca2640d981b2240e46189030a0225b2481c5950436032c063857f120625b64d28929801e5282481c8c300d6019c475c563294e3f440aa8f6a8b2b086c4d488c300ce019428096e08437046410d89a9001e25cc2ca88eb0c2e2782475d035135122c626d84d90b123e0a10dc01f002a086c098421d9f76428a10dc0cb018e15fc10d821d294e019c2ca83d5a95a3f4210ec6fd0232269406c956e8437230c08c821d2ade59cc0078617043508764618563120a046403485890b0e087449f83d501b259cca5b860f0832527c80843d5a3a614644d2421d8b124f22037c8c300de0f5427989030d721aac35788eb043a4e7c08c8501135222c4aef421d843a240e1ea80d907aa16544d246c7a9025b3a2cac50111850f5603783d511d6165437e890312521acc49988c300ce1b1a494c06f07aa165406580c70afe1bf447588c303960c94817490387aa165437e89a48b2b01bc1ea88eb118603240638595134a1aac35783632c9a26a41a1800f0436240c36290ec9207007c00a85211f5d1b1e18f96008b2b1b1c1ea88c32ce61acc03786b1139e0c7449980c9018e01ac034806712063ed484d82e706b61652481c06900ce139ca6e8f968d8f01bc1ea88eb0d5e230c2b186ab126a019c0e581411efe1b1c7c348eb9186252c37e86ab12a2158c49f43d58d72019c032801f002a0f542aa8557026614a4b7048df86760caa1eac3d50d06157c4b6459580d6019c7d884e721d1073641a87a910661fbc0e6859501d20dba458c93f068624821eac06f07aa1b7c06386b90196019c032857f11620c7ca4648b187aa031c03786b900d2007c42488938672562a432c34110910f5635c806f07aa219418f94850d2a558a432c6b313510f5603780c711861a54065806b00d2019c03288930d6a1acc4e989510afe21940e5800f1f1240548208ddf202e04ec1ea81550472038437d9554912701bc34a86b90d7e20ac3c0831f108340e4a4240fb88c2074c42040d98a32230a037c8c300de146407d80cb018e03642bf8dbc90e723f445540fb8196031c06c857f01f601bc35c806700ca007c00a81310a523f4472a81551edd170644981fd10cd036607d806f118603642e086eb0d2a1ac435986bf10661fbc41587f70a92163c23c8873295e4da400788b111ca22ac30988fc916307dc75086132d4121ce23c892b08fa246c9b4861311be22c470b892890db15243f845c180de036434185c10d06031c05c801f002a05d429e86d70db6155491086950d6621b4439944f123921b6a57944d03de36640fb96df11d60494436422380d6019472485e11cb1036635888c309fe03644ce40fb918601bc07d89030445036600789590d2a184c45f899703fa0362481c6b30d2a240c4c0814109c221ca4c0c4e1110d240e2af86830b835364b304223918601bc34a8683044626a4007821b0a321384a2688870232048c2ab897509a60ee4aa8899689c31464a82422381f61384461856300de13fc34a86810d06003c6e2821b10561e043e982dd05be207c0f78119023e22942ab8583131e151c8c489dd0746170431585d7139503ee461806f0d06088c07d8563001e086c3d8c4ff1b8a20ac3e9878111fe263c2aa82df0232160e26983b9139615862a4838f8c6626ba07dc06f04461a5434180fb0d7e20ac3c082df024625d4461800f0436155416f82dd0232134c1dc94bd117d03ee461800f043626a427980fb0b0624141dc9337132d088e03786950d621acc1118921293e3a9c17742238d661ac42af88c300de1a5427f85611f3624ac6e291a7105620a43c0878b05de088c24a8dbd1301088e14d87db001e019c03284ef05d21c1c1c783db0f62483c11182dd2ab608dc11a8903059e36ba7cdc8c300de)) (q (ReplayFast.packedGroup 6 0x6ac0d18da8839f162c0e74fdd8dae1b640cd4fdb83b64d327e9c6930aaa1b727e6c6d70db60a1244bc55d112d011e02391be9f771a5c9ed48c99192143ca9b4faf80ae13327c8d189092a469277cc34906513a467c88ef91d213e7e084810d0a793e6e2ae84d29f2305fc7484e8d82fe05e47464f898d0659ea5b9cbfd06922dca3b9c4610ee53e1e156825493631a9c10f89b09f07119c1f34ea9a7e21bda74ace9502fa05e47544e959d2a05fc7ef4f159e2a39ba7b5cf0b1cc53cbe00e807c9e3339d478c817b1e593c76789817b1e4d3c56794817b1e293c2e785817b1e393a4675281791d213be60be8fda9d4f07f40fb8b089d4308e47ce4e599cb25262747ce8f02ca05647d64e8f9d4236ba0e6ce8f02ca0732750c15b1c3d3a3e6fa815b1b5539660b281591f710bfe118822d05fe47aa6fbd6650255377e0ef934c9b7b0ccc0cd4db9a7ea093a6ced1df2ab536260ad8d889b3315642ce81bd099e12840a541e383c64ada6c9c3c3005a04aa532d5350a8127869ae89d78d3a1a6c5be49d388ca55ca4e7c42d0a75272e0ba89a5803226924e2c62b26b926fe0de814e83b307648a98d928427016401883b7042526a604580891d1d269601683c2933f00bc016966e933b426c17390e8932f03cc99f499394be072c515498f942e27c410f8a5e8553078c154822a93071bec1188113019a05424b9c231019a053a4aec049026124d6236839907d124ce4998bef038a28c2499c1cb03862992001c00327f6175a498c3932b6124ae02f806105dd065e31d81969253154c2b9853c92270ac411848eb82465142458c571271a14ea457d2330ce21f92452c1250a9e242a3bdc0e10ef601da109c0590425227e2ac89308fc304646bf43a18d0e14f42a083a12b611ceeb1796228ad315a40b7873b0fc1225e8a384cc91270d3c1bf4887900e21420ffc1ff05b921de2a88eb090e70cc494d48638aa2375242dc4f92bba4dea420c6a322f91ec61478d9c8e531a8c7ee91cc8e2b18cc64c46fd80ba1ca237dd1eb045d1b8e049808f04fe22ba304c45f284d17060798065037e4af21ecc45907160f620ecc15f02b23be206cc5551325032e3e987b480df230c06581d9134a1464360882b0f0240e406581d9134a170419280cb03b2269446185190d8220ac3c082df01b201bc06581d9134a1704007895900d2019c08f8123110e25d42ae832106a20c5c34585db92ba4e7a2e0c8c30a321b044158781108116561a8832089d3155c97741d9819624a20e6c1591f25032e06c806f118601ac03381cd0196076437e855f0de622c437e88c309d2162c0a080670cc23f3a0ecc8c3039a14040a081d88b0b428417390ec83b3032c0e682e500ce0c847dc40cb839a03640ec814100de1bf42af86f70672230c354800f05da1e343c087950fa623fc06589550ac3155424e821b0a79032e29082df00de1bf42af86f71102155c19c80cb00460cac0b6899e89c7508405942e98c7645ea111c3392b490876070807683b3073429481d902820b9410e822300d2019c032832111aa36c411b8f968447050444f855d0d260ccc36e82e500ce005401083211f22174c108421d839a0364294814109e60b9403788c3229a469c415882906721e043ed86f70abe465c2aa955f099258a20ecc14109e60b944618067063e52147bf8119039640d44a541cd801e230c034806700ca07642af86fd05d2138c27985290446216c18f891912665214a3a81cb229a1a6c08c84c91efe374c80581cd202e4374813813b0439088e0ec855f0dfa230c17484e30a5212742aa852d0b0a252c34d8223077215844a14585839613cc0638069003e16142ca84d30232224caef4595877227142a4923e8b0b453441a87a91126472a271c06700ca1404081850109c6252c0e582df131e1e1a271c50120690ba60ec855f05d21bf4461859509c6417446a89890b0a2412271c8c30a02019c03284e285d307642af86fd0a5212742aa852d11860ba446a8693003e00542c284d3023204ac16f8333233a1b74315942e8b0b0ee44e285838a9213860fe8633108d0ba62aa86931186453434d84e1044620ac1dc878105ba3a842e083330dba18ec43941d9801e036403788c3003e00840ec82e90b061bcc47a891b05b6161429085951239161629486930aaa1274861853a8b0703640ec82e911861404007806700ca160c2c58585038a072ca3f88770aae52a449d852112961a6c81a822302be054c20b8db88b2b151ca54458383b20364174858309ce49c4a3a458383b20364174806724e23dfa274c06b00ce160a174c8c30a0201ac033806505d213a408190351296072c2c1cf8709ce40fa274c06700ca23d449984e38d36040ca2642e9801e384419c82e907aa474c30b891a87ab185c49b42e99186019c03295f12bbd088e27986b9289a14a408c939883b3230c033850103b20f54a5341d98dfa003c06c88c300d601a4033806500b614a40ec893310c623d44a588eb0396046426489831f12377c80a904120760b7c11c80e109c604ec2748039070a1dfc174871483b3230c280869b2ac6076210ec23b070a1bea06cc2230f6201bc06c85950dc6087427988c31b8a20cc3f78829229e20ac3c0869b0d7201ac03480670a5214b419085830ac6491c47b83390c7e0c5ca6d86890c0623348f3944d05ba) (q (ReplayFast.packedGroup 6 0xb9c003922d0e621d5c0068226800f001c0048144a24f0444b57441b88aa106a830c06501e2034a82dc1a705221eaa228c45108ae39bc7388e790be624d20f1d05b03c6399a82dd34527ad078e0f181a50346396c3b78e5c83c7078c031808d08a2039c3d587c920b6039c13a8e74a0b748249eb41e385160a3414782931cca398c0f18e78a0ab0fb4736804d07d601fa828c3851cd9038e07180769e1f03a42404de185fa39a23e5d4d700f91dce17b8e68870f0e2c1c38e6f1cda102c04143dd811637821c1c235047239846b68383245239ca1c1c5e108c203a43b98d6d247a39d472f827507e61f2c3d783db07ba0e0c1c584d91e1d1dce074829d04720fd43b94f7fa2e639c2787ce712b6239da2f8d387065517ae2f885ea9de310244464e918a9218dc226409f866a027c0cf4e7f81a64dd4962932e9afb35f471e83f5224d35f61f683f11ca135be28985191891359e7488f0e976f0d045fa4b7396e60cec5db4d4d97620cec5fb4d4786820d245b84cd386822dca5d9d02d1ba605747bf4923ad2635f23aac5ad0bd11d460ae816302ca3bc2390cd111a1a1104666471f8e3e097c12c8e828e3f39fc12d8f8e8e2f047c0918a028b1b155cb694297a9ce3892143c28720a20a4482a4287851a0a5c83041d581ca07520f3c02f03ce416c1e340d7850e035c167858d2bb90a1e9fd82cf050e1a4c4ae87168c0311d46b78601005e0fa238bc68f064a502c6758d4a8b1b16344cb9213241259d499f8cd28b1b1a3c192428781ae0b3caee427588a616341f9848081af1a3c167832501ae4fec34982cf2b9233e40af940a81af1c7c07180d70c761b5413a80370d1e1a4c1678257064a59f43a8809b0e421ebc38b8077046e346c33182870bf635342ec860d1a8a115cb1783dd0a0e2eca3a8c68f02ee567238fc68f059e0c94b2640d784ea1a44347869304ae0fac33686630c3217644918cd71ace035c69285fb040b356c0e9c3f12bc5035e06b83eb006e1a44349823703a650743aa871f0ea2026c1028177023e0eac1df812f19cd248e34783eb0d260b3c1ff8325176509d613a82cf2cfa351c13a957104de248c167967b088259d6347967e9a8f09d4ab8826f12461a44349967504ea0b3c6a3967d8d1e0c946694d4784ea55c413789230d1e0b3cb3e8d47087a59fe1928d429a8f1a3c1928d46acfb1a3c97583251a9159ce02986910d2659cab3dc6910d2659d602c83c68267015c099567387260f1aab8c2cf200909d61678275200b1a3c80252cb8d221a4c00d92caa7f71a3c167832527f655c40838cf12cdf056467c564d8cda3522ab8d3fb059e1a3cab8562f8d221a3c616962983fa2b0a4e1c68f1385502e347832519c94fee00c82d1059e4fea978c6910d1e502c97884f9190a07f4573540b8d221a3c34984f509fe502ab11c47507d1580627c8c14abe31a3c18e8cb8a7f745bcaee4287a7fa4fec14355e3877e3552aeec68f064a32e2491c02f003a248aadbd2590a56355aad7c3bf19a949660299258ab4b1a4434983beab3b1a4c0979571864a33e40af8ce4aadf048c5245551aaa2072c0e289e8aaa32aac0e189f0822b04540ba498d81e62632aa7cba306762f92aa5d509155951263199448aa6f11a4ae0857eaa6b1a84adb552d81e2020aa6ec0f10101536e00d802f078946a624a84f9096942e609290b89e3345248d491449b07360c78c54d98a3a493aa5ec513121552de2ac851d13a94c4e04780932625510628e8d7ea783097c12d8f329fab152c9e04f1ba04a05647d84f1582aa3d5a784c6a90282501274fd4411e113a7674e8fd502fa3c6a74bc17d1d3d35ee92d82dc9af33a5c78a4d759af252dc6ba82591af552de12d825f1bcd26162a58984a95b030c060886b06b5382e2a985409bcb07f46f548d391a6091c3714d799af237941318e0aa5474a8c17054a783fa3d867b0925485b700bc01682daa94318ec977549f8aba4d5aa4dc62f0aa21fc2a4cc62d2bc552264be8916a8ff54dc48b54758d9a405a95ec3352579518e14380ed2441047608e82dea89f152c3f851f18d2247c2a25c68f0d2614aaa17c633115d509e07180e11a7150860e982dca817315c0fe8ad0a7371a74919538daa9654b45a751f184ea0832675c4f30da61b54347815702c2058c8f885130a3233e46758caf064a0c8417c837d258603c467b808125e2109c2d4533f88823522978c6910d2631240fe8ac8a3e3058c0b0811925e247c299cc059266f4b2c10852f18da61b54978819ea3e3048c8f852f1a42632ba95ec2c706f94a6e92e935ea09f18d48275211a422170a67ec3fd07fe35522c4c4f3139a33f42c4858d1ac935662d694129aa7303c0928a3e9a5b18b4a2546218d1e34b468f8d531aa2356431085e1193d251e34e89469d5f307c7578c08a4b31a443499258a47f146462551f18d1e1a4c08f8a4c9def048c526419d82321b4c36a8693033a3bda8f4c3430e51475e09289eaa37f0efc65e51a58da619f49965197848e0cba8bec1fd2519454e92d96b4a187027c14450b98a9e46ea859c693066a4ce2842c30f062606ecb58814aa09f0804457504ba7364772180c68d0c0647ac18050419be60fdc840503b80364bc2180c2af060208aa80bc1fd115d40561a4869d236a502c92a5011878e14741e14db780ba017c0318db69fbf) (ReplayFast.packedGroup 6 0x127434b939f09a613cc1d1947e8827153c09294ec87d3039490243dd85da136c8e643db86920504283941087b3091c77c438b89f20e0a1c3c0a703290e0e24a83af0a9a12ca187c8eb10564532150c63b1fa50a6e0df857e84571a24340830e844f04bc221422580ca107cb3c421d86660df2004d299003a4baa003c0071cb6002439841e389fe142c5e641ad8be64f7a071c3f501c5043e8f5822c8013397c0038e5b035a00247378827021e39ca0d6c4151efe209c73996f127ad051620a85fb27760f9a087c4291cbe078c738808100fe02fc00e843281bf0e44778400781be001c72d8019021e35b472f815b230239d2087c0070ead01ce05f83e0800f001c0398e79021e39741598e6b055a1142039c10f1cba001c0398e67054a39ac150845080e701cc7318e6905fa104a039c007017a00640398239070635b440d8e6e80e700b4039845708c239cc0a28e6e80e70184421821d000e043c72e808902260444113802d24a21df490780731cd620dc72f407381a20aac73281d700e606b4737421d821e0e2c72e41ad999606b2003c113022200b4665821d000e0e1a0d6c5ed07d1001e0d68e790536009400f8007043a034c06a87251cd608ac731810f1cba089c2f08461044906b60d6821d0e4a39ac0898111005a332c7b885d90bfa39bc1ec829b004a007c003821d01a603543928e6b0456398c0878e5d044e1164112c2250717068c72f42258112089417292a6835b0a6c012801f000e087406980d50e4a39ac1158e6300c2043c72e8089044e00b401586f11cee06b42198e7108b64fb49288777241e095473292b105ca0d6c1b3919b058a399a14dc21d022604440168ccb05360e1e737883d082a104422e8d6c85371c94735822b1cc60a6c2368e7885370a6c016810f0222044c10e8025003e001c0698ccb0456398c2f5877301aa1c9473580611cba022411380f907161bc473b81ad016a1cbc39e87e30f7a0e1c1ecc4331ce10e2e003836505f239a21c3c1ad071610bc0b786230c3a15447b886df09ca15ba10ec7251cd608ac7318061021e3974044822701f2006401280bf089e206410e8e6507ba0e1c737846d1cf2490423b84711ce639dc73881ad08360e2c05a922d0e5e1cf43d787bd02de0f6c1ec842f0bbe178c26f446d87061d721c3c3dd0456398c40c821d1cca113c05f87251cd601840878e5d0112089c239846d08ea39dc7388e79035a1cbc3de882f070e35b411c875d9cd24c8473343dd821e044c1ee8e6f08e611b42a143dd935639cc1158e631032087473281d7089e01840878e5d0112089c07c83dd1cf211dc2388e771ce206b420d838b016a48b4397883f0e7a1ebc3de85df0bc605bc1ec842f09bf137c30e92ae87bb075c227810f1cba089c00c80730bc21d741ee87b3035a0f6c73b838b08de39c24d5c819043a399422780bf0e4a39ac1158e63021e3974113802508ce49042348e6f1cf239dc2f081ad07b92066a738e731356397a1edc44f017e0f6c40c8d6d07d601f23b9c7731cee117cb118e6e8ee7588c73795b108b239c2392c10f1cba00ac12a8451864e3992115cde10455104e003814e845700ac1154227844e0a2c015822b044e104c73c829f0ee5106e1fa90551ad9104e113828b00564ada14dc21d1cc9089e73182951cca0a2c10ec02b04a906860d4841a828b103c97e40df800e052a058c239043900360798080800f001c9fd8d6c800f001c9e98e73267e39bc06783ff07f639b473a4007a7a639cc003933f08a1001ea0e8e5f001a35b40588e6b0376396c00393d31ce6539c99f8e6f044e398c0d080bb02b639d420992c729ba39846f18e6681634f4c73994e7283a00346b680071cbe089c731806103420a6c8288e5b037a106c73b4007a7a639cca73933f1cde089c73180cf011a02240588e711cba0e640da81b70372396c7358e77000e136c1f084131ce9003672f800d011239740da9386801b089c73180df1cf2051406f8e7927a639cca73941d044e398c0d0872504720032a73c0e71cbd50762ec933f1cde50746b68415267e39bc06783e6a83b176499f8e6f27a639cc067941d07c64ebc1c893d71ce1507622e933f082239ba99fd3d31ce6089c731806103424cfc72d81bb036a06f47358e5d1cee397c14d808901ce4fec6b683f508354feea0e93faa9af0fb4988541da7a639cc99f8e5b036a397404481a1044e398c0308e5f01ce06ec735829b037a39dc1f5841aa7a74f4c6b6842727f702ec04053d381be198473c4e6d880e39b2962d3f504a910362068f829087039472f4227908603341138e689087210c9628e5a8ee71dcc7354843908639e406f8d6c9087210c05d801b22de397c6b6938782b2396a99fd2c50e631cc46b652c59cbe414605d815b010210a473a49ab81ca19b47334843819a4ada06fc0df08bb39d40b28e5e81bf397c06681591cb639a406f82271cc5037e067845d02b2396c73486c9258a39bc06f81a100ba06ec735829f036a3974044922d0f5e06f442189ab07d6107482883da935714b44d5852aa58b104420383e10a5a14ac1cd923d8ab2134a421c5d90bc2210c737445d88c6117473b81bd27a5089e17e822688bb118422b845d1cde39cc738840d22e51d5e72d873182b2397a113c22b005605320a2c28f001b198c733400982b639d2003c1af00be)))) (q (q (ReplayFast.packedGroup 6 0xcd419896a9145e29648d696b98efe5b4cb5c51ad947e27e452c94cf14d60edc30283e514e20f4c19296f123595b4e19d96d3143d23be2d688eeada70ce41a08a792d771acc2b986f6ad7348dc8a7849d065605b449480d914f2157c35086e6ad630d5c32b56af907e180ab54c3352a4e5aa453586330d9e1e24a6789f8ad535abc3d48789066a181453896a9066228bc5318a590c2627e451f84fd07a611f416e836f2d2208ec3f687b708095abe19a95270d9e5aae3178a74ad530cc419a9693945e072c5314e719ce20db246fc7812cb51e4e19d879311bd57660e2811f05be5764aa0c5172a815a0637b87ef2cff157c9d9567d823e2882937c34124dd596e3f587a30396596c8e5567ba0e6435411a90a0aceb03943b3565b8446164293bd27706d95936192902ca393472416f4efd847220ba6cbcd9702ba3bf2b17c75102c23622894d12906c149be1b6926f24a9589e11693fd054609fab12c123023e293a473c1c30ea236320c0c8e703013bde08f8ef6ac330cec9135615823e3f62afbc1c72d9d57b68a793e4abc71a2477855c9822a46840ba4fd983864f227bbcfd91eee05646e155c58db61b641d085d68e171c2c774529fa53e4deaae1c25504fd4fee9fd8beb03862982ad4ca21039628daacec1792d9d35361d484129a8f351c6a652c58d0a19fc34592c4829304440a4557196de1502a6bc349248d247e319891e9cd7072c735427581ce09d2374c6310dd122c62a988b0a90300aca404ec386663b0a9b9c54f26e550f633d943c8f7b114ca6b4307860e1ef23e5c0f10f95065e16781968c13136430450a78dbe429a454c6b91151519631d9464a55b1554956498d884a26324d4c087135155be077934e9ddb0244776553b8c6a54eaa7fc63b2c3124b62ad892ca7030cc49c054fd8c762012a73c4572bed4fae31c93ea9d771ab475d548180325b52763c6351d8d436e2ae90da8bbb1774a7e547f82ae5b6221bc557086d22a634b88a8a8cb0cc4b6f53e9a0125892864c62d219116ee16b85baa39f153c9f4511f841a08440ee8fcca06f01548e74e45825604bc02b8904861700b40a6830506160e7271dc05307260f0a06dc0db206d38de0db93c49afb0dcc36e464983661b84324445188a235f41fb83f307de38ea228c4511c6e0ff41fc8e449c6f447c1ff8e3688a3114489052b5a56a43f2a1ec6810d12188aa1ac129024e2492a0ec2af04614fee0e281cb1459412e2a483af0a16412a735d6cf24de39aa9fcce5705114fb6af69140859b158c16653d78c7642ca9e9c33b28514eee35391b4a70f192c71c532f8af64cba9c2c63b059e395cb6f44eb87a613aa99fc34911c11e9670b87a524f947160e5850d23894c86350834124f65204373479f8f3e1d6426752bf8ab60ccc95f8726a5d3156c2d452e5823256a296fc1c32d9d247e2a694fe827f153448f413b827e04ec90b52dd8d22519275ac33b065605e475a52b78a0e5852958c6c929a545d62d6863322ea23ba957c54f1d71111e3498446a53f49bcb67525186ae4c8a920c5ad0bc91146228912ca47f546c972445d8662117225dc125097540c60b483a326be20ac4dc88289e373c6c7114fbda0623ef40ac8e2ea46718b431a8b1ea41f045c29f5157813215448ab826ca3d73e1c13f51c78a52122429550558c6e513a828c513188d402628d85070a263012740d5c52b86301c2828c3c935713248c2476781161d9a38fc9ab0e3e3a027ffc2db07393fee10f814105dd059e0a081669f8f015c264918702613e86a1a80b29ce7046453f8e730c22182c5958b2d03fa257c4e84f7f85c6511442b4ef186220c4c157810e9cfb402c7cb81591bf939e615782329cef157c06c4e758b5a4e3a739c6330c222caa738d1c705d539be0fe88469cdb0804a1e4e6b8a324dea734c5471f8d399e2a395d29ccb05b48cb4e6389ea0e0a72fc341248d309e61d8c2709fe307272ed19b0439395e10682110c764a4a6f0c41f077d197e23b82b30de2155c0df8e571cba0ccc0cf8e5f1bc2197c048919b0d2604244ae866101ed197e15981bf0de20d9472f8de1056606fc37885571cae3974199819f0212024423b85371cb61b7435a865f0d1a0bc4b034e61875e588272fc5571cba0ccc0cf85dd1cba0acc0df86f10aae395c32d965a9cbb0acc0df92de9cb71bc423b8f708cbf2494024865d0cbe03da72bcdbd06c1378637881bf056645c404883610aae36f2511c11f0246288a33bc5ad0d4a19da6b6c62d2c4d332e2fa89128cab1ac42bb86550de52ece34c923289d71a943ed87e709d52dbe0ba81b90a7526ae04b871f1f1a098c7d04843812e096c493483f873a0f8241ec2af262d20be9fc882f07522af2417c3af27f1206e08f956e9033153c73e47e3a5ba1bda3dec1bb055e0d6a3b9c33b06922f2a3aec19b009e06623abc6330c5e326a150c33105411cc6027929e82cf047c0b38725abb20b7a311c39d07c918761a08b6e8bfb15d42c644e583fa139417145eb8bd617f46e88237201117f611d82351b9d17ae7ff8dcd04723fea2f1c1bf0f2115be0e192e889cb51142e344db805a007409544c7898e136c28985191879137e289923e89b7131c63584c70a1a31121e8c3d1270911b6341868b06211176167837888b7395472b86e11c6911466be83fb1c8d10be72c8bb28837) (q (ReplayFast.packedGroup 6 0x5401088c7042223349b481970d324d7c2d6863f048a20ac41888290f021e5440385e50bce0cbc16e83290e0e0414101838d0eb522ae455904f0c26231a035ccab11fa008c4a4861300ca01ac21583a30d3a1af441587f7118e245c4684cefa1fe42842f0910a9293008c47e8cab0d3a1af441584f3129233bc45d891f118d33be30988fc9957008c46a48fd80465a82472c3330701008e011905d001e008c06388fd12b24534415878100de156416e955b03fa23944b1898186624b7247ece1b0a2614ac0338065003e005409896e091e3157c87145dd846a32ca23fc669264d082e6e98e2d0b1638a209ec13d0366469a096c47f242d02e600a80211b52082a011c06f018e01a40328023059e18ec05c8da90bba45ec65585ea8173031c3098331017200542ad92212709008e3098981091215642ad88f1002a008c1e38021041e007c096888111fa3cdc79e8441000d26066778981002a007c09580210416031c309866911fa53644408cdd264e3cd24c0c015003e33bc09580210416184c47e898129b22202677c0c70172007c00a94d90262029c89f4cab80d2019c03281d91c3e33bc11c8caa9c3f05640a98ca89b53031c198801500424d2ca354d8f823e39024c0c06900ca3cc46c782391e6525d606380b9002a44fc39b80a6923b52d44ba891d00d2019c0a08f9d00d2019c0328141299236b2064c4fb2311031e0639271019124fe2af91e691cf15549cc40c9819236a447380651d1e37d44c0893f1c3d3a3e74788e7047224fc8254e8f9b52404a727c16302ba08dc77940c98042032400a82111c9e031a6d4c0c9018e019c03280211d1e3a84b178da89d1f24fc473806900ce01942f58e8f02ca056c0e682351b593a869a68e4f8c2a0c9249fc06f019219b430994d92c75032603780c910f719b41eac5530b51032603283d52bba032439b887a87ab032447380c7003e00841ea8ea102aa393c8258f55253a4d3449f83249c9f03244738069003e260411c904d1a4e3d2c31d8e4f2c8a4a72750c06900ce3a847d643d591ce0f5411c94c887ab05740b280671ef9032647383d5019202e4033806505aa586c15c8e8f1ba23df40ae9022a097239c034904b02ba41a411b9094a09701a40338f8f1f2b08dc7ca4e9b9aea3b040ae871e9cb3492417648b98c1e22e2466c8cd0c1a5a82473c8e71cb223526d4c06700ca1d446d481571b19396630b96a090f70f540338065003e005443d4989867647d48a248e7a4fe031a43dc87b0256047c47396e0930301a4032823b046a38224b4c33505012546317925e929716b4272493f866a18f4b33493b8c66412a490c6331ab1031e0338065003e005406384a7127d031e0338065003e005449f80c712760f54033806512920f4408c91c900ce01941e881191cb20b7c03480670f121e0441a87a3229a0db449083390619031e49d80c7131225144a4c51d00dd25160338065085d16162c28fb8927f04c4221493b818e4174a428119001e019c032842f09e640d44ac4919899259b2063c069001e031c45c806b002a0084305861112d208444b1891903fa198c49f48c3927641ba063c0c72ca645ac4c09484818f0f5406480c70c2e230c1b189450c1625241a190649293003c0348969271622e24a2c61727c1250e35686ca926f147c037491980d20194b6648c380de45ac28f88b5a91e52121eac93707aa18344a243d587aa01ac03488c3123222d449fd06f209224ee2f09076916b24dc30994c51169246600a80212e1624da461c94b00ce0f5403488c306720c3448c863f0d3224dc30988b51286087c9af85ad2b55230e31f894b0d320f54034806723b2246418689510de225242d8893f00de230c49b894b09123a6c49d84952a053a6e2ac8e9a918724dc4a584f309fe13e4461893b091215642d0495192960d7c4a851d9926e0f5445a821f0c26198c8ec9470929724dc30b894aae33046426a5717847638221eac3d5064953662ac94d8ae2b15ec06c57138d321a7454e53ab98564c0c59552c585564b12756c14110813a7e2ae84d48c4b4eac3124e8b9d163a7a74ece9d02fa05ec7954e9d800e05e47564e8b9d3a05fc0bc8e8aae2302dc03e570f8daa0e02b86c7750dd149d612c8eb680e70e442058072a43f012c90f807d017a4fcc0ed9274ae17184c10857098ab21352b83c4a5094600c290fc04b22de02f49f981db243d5c160a98157207d5c0e27c850b15a9115e22b8480ae0304346c541339b1604cc2eb552380a20842a74c5492a453f7e28391e09eeb123c337424b83ae0a541254dc19b82068c0d58f7a9b8353a47ba4da79fbe37040d28da69e2b3c5471156ff8a9e049499556fd88e210ca3d6c0930f59482e044920a8f630fd43d856fb8b5a07f42e356f9a5161aeab7ad295062d5bbe2a8854d14655bb62a88a38a7b315349ec56e588ee19bab71d6e309f6144c5d056e39716141c5ca56dfa782001ab6dc557033d48b6045828d24595b66ac1850118495b5e1008bb2a4b7496c1214979ab06306c28b8c6a8a6714dc4bc8533099d57f6afe8b5d0c623262b6ac1fd2a9a533ab5cc4db0015462e2b98994819713dc8c580cb080146b619a8a59235a2934b54c54d295146b636d91ad27320cd4b548331145e296408c96b905bd46b619a89f9074646b41dc8a6b2da718cc0fe9620a35b) (ReplayFast.packedGroup 6 0x3e00787ac9957003cb8349dd801e40da4bcc00f286925d60078e3692d7003c95f4925801e24924b1c00f1cb925660078e7e92af003c95e4955801e5b124a4c00f26d5084e0078212912f003c44b42c7801e0b1a4a2c00f27e124ee0079568926f003c9ba492d801e3bb248ec00f1da9246e00796789207003cb0848fd801e5a92474c00f2c0d234600790da919b003c9e248c7801e25aa45cc00f125922d600793589103003c8b847fd801e466a069c00f01a5120e00784828063003c018466b801e451a2f3c80b100504862a695a6819325dc72140b983860dba035c06b017230243198ab70c165b5460540b981921ff40908c190b5e4e3c05c87fe82431ff445a806b0192182c3fe8121146a306455c83af03fa5392090c495019201ac090866b11aa1ff42f384f5117222046188b830b5e0ebcaf948b98a4e474a440c7fd019201ac33588d51101179e3198c230bce474c279943a910312542d686a528b1179e60983af16fe308424a85e68ffb032451c854f11a104860908c090ffa15142708ab68ffb04840648a33181201ac606866b0c5a301c2a58e6f156d04863fe85450242220409087fd116b15142a988cd0c66032473784f5092a475c9be47fd80d60324090866b11aa23343fe8881a8ba30623fec63309ea12543f99401233a533c417466b8d564cbc34785730dee26541c581b702ea1294ae4438b8ae624a4b1c853e82433054035860b185203240908c1f0d4a30ac2d884951ae63e82090ca390a9e2f0c35585730aa6561437b8c1509e60ce424a81c30241032603580c91812155c9d38b250c1622e460540c980d6155c9d3838b06660e3c1df913b28324bbc33580c90ffa149c74089a32966085460c83af048e431a3fed13b01922cbc593849509ea50ea064cb2915760ebc6118c1303f220443fe87d7019119ae1c5838f227623421c5c06b0cd6155c44088b50a8e4e9c3058633118e1fcc3fc87d50716385c41794f2918f18cc2a394b3164d22d63058c13092a22d2440d3a71786307c5958547185618c43678775157a0ae40fb86e8905b2af488d8b2a8cd7003c2ab86ab0ae6514c37b9611036e17f4483853f09464baa32ed225164d12b66e28c1280d701ac6048633095a20b4b77866b001e255c2b98553132a231c605848f090e16b49f88ea90df21a0c33c8c0d0c7e1974494917b02da5054592482d895a18cc1c78880895b18cc6078bbd095a28ccb7787f1105623a460381c71a0220b2474c5730aa6265460591e509e65612256cc0f177a18cc60684ad110344ec335cc07181e26bc60244ad92ae15cc440899511b61cdc6058b7b164a0cec9af82471fe101ae0358d010a9a12b43358c1b2a0e30da035c00f00d615cca298553118e123c24393f10cc21be2386c0052a8a02a2335c633117d0e3e00783330aae15cca29890711021b74335848f090e4fc4474438b9842398c60b406b871e15343868633071e153438687f3233a1f5485c806b071628fa386cc2d182a35cc3864673a4a601a21c7c673227623f4481913b1a020ebc1c749038ce644ec47e85570c760cd436e83bf1a0214941d78d5691fb30b460f8c2b0c5e26bc60a46738ae6514c4ca84ad11021cdc46d94190a9a19ca46dc00f0d661bdc1ac96109103003ca2985730cfa19e42fe96108ce722043f9883b0faa48dc3398bc907162efa339c8db048e45143398b8691b730dc1c58c1891032cc4596948b160112b66168c2b0a9a18bc440438f871e18d43f9940125821fe410084ac871f2cc4594838f164d21760e1811f10b923562a78547146d2346a548c14919b0ebc6968c22918f15cc29585a0917f1fcc9ae87f90ce24e3a10dc79504360662339c38b16f90afe2a683af127619c43399455057d22ee48f91dc917322ac55b48b598422aec60994cf0f1219da455d4cf288a385a416c7f322c620b42af91e5132a302a155c2551f0e0aac37a488193ba3052433c6350c5a2cba3adc75b10ad216670b81f905721d6eb8687fe8bcf16b4353921088ff0ce4195438d86620e02082c1250266001a07dc4f91839031e60783af185902e63c4806a80df155428f958480d728d496c8c0480d315cc3794067a71e3f9c1c14021adb225e200fd1d10b2d0056893814a801f01bc0638015003e0084007812b0666599c08285590172019633385a8801f01a400780c700420c64032838d1dea03ea032c0fb004201a477a80650c2e003c0638021063251b2032cef5001e031c010831900d6019c03286070c1e22e448d89631c9e05040fe8daa820b02e4034800f018e008418c801f002a04c40828ef5071a13ec48e860f12a90e36010890312b1041600a801f026203ee05c806700ca5b8205cc0690d920082035c06f0aa602e2034c8b5004224dc4a24023870a03ea010c06f11fa008c01094d911750086010801f002a129c0984021a90a01bc01188d52d420084063806900ce0dd4082838d117601ac4ba867f25210e3603380650a3a22fc28396e080d7008c46a84a700d50416063802100de19e42a9847e80b7046472040218042016c21188fc80b7016c037802311aa031c19988e521c60c841be855f06720d446c388da80b7008c46a802300b601ae44088671176153ca5e405b8042008c00f8015025601bc2ac96a108321352010c8fd0c2601ac01188fd1956216406388ab00b6))) (q (ReplayFast.packedGroup 6 0x5a748d9465ba2d64bbc97c865b2356268a42ccabb100320044f5480d80d60a8403748019526059c55c47a580d61a4c03781810d564f5c43a820d093a4cbc4eb90650ffa053c08c89871ce60cbc40087a503f22034a4c8c1905c21aa40a0877f1f1e36ac3c5823905dd2036b018b848f4b2a4c55c8ac104021e92400c06b0d26060435593d700de1274197820d20ca39cc4eb814f157a2e046158c1503ee1e960a082471f190cbe9fa825280df20040378aa529322f1a037c8010302182c037832f101a216446c81cb03f20ae43d2875b186121665948c2110b2308a46cd499165d20367728a7e90032f0c0378b2b157a0ae40fb955b0f0a1dc43748c2a80df01ac0c093d7100201bc30586ab1dce203446c88df09c22ae43198f9c91bf308446f8aba93af15f470881b701b1237e0fe86330b5a449a46ccbc5154a59f42d681fd0c6654a2406cee709c227aa400c06b27ae06043558bc3221628e41978c1f182a047c314c5010cb90cbe035806f0303203446c8a3f03022cc4616806b1cfe30dc04c86350b5e091c13588df0ed60cbc400816d0c5210b479248d9901a060459888d9185a01ac61b8e7f048e237c2ae832f02da1274b8a85412ae60aea46fc5af0c6a1e5c3cc87f90ee220242e48ec7087a18a20c0d0bf030123664068c2d030201ac349855905d22cc431a8f071cfe23643c88c330b5a1274a958797232e30da46cc6930ab20ba419c9012901b3bfc3198e4f13ae3bfc0c0806b11be42fc406854b11b2155481848d9a81a2c02406cb2911b2080424e855502da21142a0880d085a3de461148df8302275c77f806b0542403c46f8a011dce503246fc8df0a921574818c49d2c09237e24e88df07460aea807c2a116fe2c0424e8555170a16bc2a4953a9c9f393c0c048d99652080480788d92471403e59496d71841275e77f8181201e393c03589d704020b745d9877f246e462c6188f07232d275e4eb86930ab20ba450090db09e65412727c3511c9d3bfe77f862f185501c634980709dff06048188c1f1dfe28e460f854b13213bfe85f8b2b00d6157461582470a924db49d5816d06721e4461486991dfe16c421695b522bd42fe150806aa063403c51c8c150d363f9ca82500f871e06024b3c473107d1f8624987e091bf2ca4a5c8c22895b16b434c90308303060425688df185a30942a5811f237618b461b48df895a060446f8bc1023e14648f048df83860084296964c8cbb237c16f4181895a1544256806b0cba2f240e1811f1e0e060232ec65d095a259c5898bbe92cf18cc4b34b13823e3f7a4b3c1c30fe2489c4158339229a4d7c3c88c168cbb12b40bb8fe7218d12b632e89671dce259c32e806b162612b46e6c549184912b69eb80210a5a373473687a3105645348f284ad182e1e4419c91cb177d3736593952520692c4e4b3865d146f152460f49678cba259c51f900f1471259e51b82e512ce01ac349873716262cc46e68c1b1e124de2589ca3712ce01ac34987370a8a2c4c2838b271832366e2d790be962728dc4b3806b0d261cdc8a4882b10521e543c58d9b29622c4a6cdd3d3228a2c9c1238c18946f259c03586930e6e507c4f0857311b52786580910504024a2a4b3c967178630b460a914d105215cc3c588db27a62e0232ecd9b0cba28e451090f52b5228dc4f086b3063e14b481649e19e6618b451e465d80d64f5c32e89e1228e43cc31a8eed1661451e8b8863516262cc48a38b28a2e32f0c6168c1f228f072c84949e18cba008403593d713c24f54616465d80d64f5c32e886790ce2cac3188c2a8cbb0084035914727ae1fc441591710d6619745e48f33184919768a6865ca28f2f0c5c08c1f0d663cca6cdd19b05ca366c51f8a39146a275c8e84d9b80d61a4c8a391d90c66366a8ecc6930e6e47642838bc916624de43bf878b27a54766a068b269b371cdc4f0c2e51b36278460d519ba33628fc51c8a3523af1a6c8e8c507240d466e8a38633233547265c3850716f9466e8cd8b8716fa141c8b8519ba28e01ac34987370d66472437b86f50af2194c8cd51c986ae0d648cdd19b09e647244ad8970a393236c45a92e8a33719746cdd2251b362cc28a3c06b0d261cdc7f38b2b0c6e451a8b8c9e1170d451e6168d9b1829059e0e2850102cd449e08f9528a01f51d44f54f0782da403a3fac7f510023c1a885c06b1472152c0378c1ea20b2e1c8a68b7c8cd719ac26750f5947e146451b50f3985a146460f50db8ab256127cfcf9f1c89431e6168a39182a1a6ca82500f893a24a27bcc247201d3b9e2a88549146d37365e4833b170d05760e68dcd200e05747bc4dcd839a3732772cabd2c062b02770cee71dca10e421a8ee09dcb43cc2208ee49dcf3b9c882843d21e9419635583330aba1a4c36e8f9b033e014c1e193b5072a08741a882daa0bb15e437b504b8aba133c26a849f0786014c0cf5037843a16541c050139cfe48e27f8c3a31d3d3f9e616850718293e861d1955f2be93e762808f338fe2596a798c3a32e320b7a77ac20114fd3bce19d81cb287250a2776d52f09fe2c9a76ac76f03313aa69dc81989d430b6c41f4e8f8d0e1a2cb574e7f84022cc2731c57b0df138de1698e369cbb199437c4e4f8f22186271bc7fd126e584a70fca3f09f228d270dd2f925d1385e34d925e9b5303b40544d73a88a5bea3d6c62f244d) (q (ReplayFast.packedGroup 6 0x1f8e0b885730fc5431e2a99570a17f07dca574f19848e3c62832d623261a1bca82ec0ed26293de69fe8f78a0a31accb7a88f486af0d5c3299322a063156c8ca5015995614ea809c5490a9a312a807d45f0abe273a7d7c10d2cd93e762a889ec9e0f2a9cafc8aa89de31a0434486870d223bc4083814b019a06ec7834f8d817a4d3a7bcc22d05460a02792c1f72ced25deb8189769e3f154c2ba85a48b671dbc2d94f078b6e08b411541e383c62f6c27c8bce9dff070c4c94ee5838e5a42763c6371401297e2a4855114bd3abe97382849d5b158c9d94e7f85460bfa739c6b306b24172735c5070a2630fa730c5130a0e3102727c4932c11088e9d982232381387e1da891a9aa718cc4364c518aa61b72107c02f003a083a618d3fd27e60a02613cc6f190202cc629446d88da043a608c0d908de2e125c4c3330aae05c444e49cb91ce272c06c489d913a36f25c2c49d0aaa2dfeab881090a812db605d95b294cb0cc49c24a218d7214b24f0c35906ae25e24d1c693093a1a324bdc04909a525e6242848d01a525de56384ff159125ae00393c11e3d25962bf81b90a8123c63178633185523862ae868712f2133a46fc11f03863c8a46ccfb702b238a23e1c0d30aa61f0a46ac2812a460a1242dc0a12db521267d784ce908350643f8480d8a3630723e0c50720a1187e24e861e88cf119c41f4483890616a2381d6b10e051dce47a84771c711d6e31b91568e4f0b749d8927a8e07156c97485a30af2120a218c5710a76241c21892ea8c3f1a4c91f45b3820e360a2b4c107062515861a780d2896b1254092897709690f7647e868c87071544510421b8aa2284209ec549184504e609c8b87043604f40358c3b06921a8c616838305422cc460d8141280a4de21c1ca3f181e153c6a98383166239fc31a932a87070d2496c877f246e0ca4122819703de524c61b413d827230b45c3806b187604f46128383186e18b42b0854910750e0e6078547185a18ccb148846827b086c03583210279086e09c8bc900d630ec5c3821b26e228fa10dc13900d630ec6168b870c662f2410d93d71cfe3ab460d421b8272303c10cc54d2ba504e6406821902720e0c2798561273e1dfc81c4143867221ca09cc219101a04e410d818102865bbc1a4869d0ad23d043c6884d07ba30122b4d26707b71e0496c421b8432203409c937b1052453c1ed8569043616cc46a854b180d16ce34e92068ad34dec4158795248605b4414878b0d3a0d24175821712f6157c2b485530a7e14f48b984930d061a1c40f91550b5a16bc61845698f024b6460443db8d3a28cc45d8a388433203409c8218876326fc7dc43a58ab2168a1c1d37b0ac220a210cc06b185e290434e86330aa2497a0a1d601181103ee07d8c10827b0ccc2ad88e50e4e534c9d081bf036e241c6de875d253104e609e806b0272050c10c8c270a32299460f421984324dec414856126f620ac5c08b7f05422c042a4950c843301ac6178b8929620a8459941438272050c10c83831d5e29948be850b156d0e0e09c814304320e0c9bd8829229e2994a6b917d15710e0e9bd8829229e086e60f94d7182908660358c2f18a252bc0fe8ac4828704e409e806b17122e045bd96cb16fe4dec2a3882b02860ce4a8688731601050e03588d9171104e609e814304320d2409c84f306421e9209cd37b10521e2c415869d0b0205dc42491fd08c60bb40d8879507b604e42b4832a843301ac6178c3904360ce410c421b843a21cc15b8b33158a07e43ad42198666156c60e81412852501c3c681190435050e09e814300d62e245c08b850d2e0e0c19c91c904310e0e4398b0122b62a4a10cc3330ab61a4c424855f25f2241a0a1c13d101a21041a48143043213cc3b94219843245f455b4219a6f620ac3e9917d07062ae20a1cc092c022af480a896512c20d2434e897b26f647f4a08855f105620a448387c10fa61e2c23c82eb182a153410c849510b646a40a1881f07620e9408c8703227e16cc04b862f0c3e1122420c06b185e304456281fd0c663982406c06b171220345c0413d80d601bc46f88f1027a2db40109149253e49348d3413d91be01ac03788e111e204f41ed8bbe827b05dc4b5813d27ae0f6c5938201108104f62c0914912f659048d3882b027a118c4d1496b87b63052478c06b179623c42838c1c91e31a748d3909302a65132470c8df00d601bc47088f112d627845b6cbc125c62efa4f0c9e1180e4b8c60249e182ee27842858a65a2fa2aea4f0d14912f6590494f91a71056118c0d48e6b13470f6c09c87950ad23ba24b5cbc31cd6307a478c8df11e22382420c84102b61e0a478c55b27d225ec2af85a5238e168a470c06b185e304431995f91839237e035806f17122e0446c88df0d261cdc4f048df8c662decafc8b7c91b32dfc9718b7c8e5305041a48729285115861a4914f246e15848e6485982822382394c78d0e521e542b0c55f0ac120368be8a928f4b50b44b590e28ee723c46c341819c3e28ca037c06f0ee62db2037c33b06822e22035c18100de01ac32dc31906a238e4331837e86e35ae4ad8406b80d6060403786ab0f4a0dc442c8875265e275c3fe8555093a203410686930cb6182c37d95c911b2385232dc6ab13ae196a46cc541130e002a32dc555093a1a4c30586c92b9229921b8c6930ab2147c8b5865b06e2) (ReplayFast.packedGroup 6 0xa9e54887e116e1086e10d891f0d8220d43d488330e7222cc00982a70d9a569c5098a95038602e408f8a20854f22cc00991471ba9086e00988b30d720c8c4e189e914463754360882b0f0226c42ac8863142a2e3445882df0436046403a82a711ce18141f2920929a2286a4f4c9c30026247c45986b9064627a40e18a1694471b04415949b23b12886aaa8a0f847605aa4f4d5492059270e00988b30d8220ac3c089b10fc250dc50c49b1a86e279a48fc8b30026283c08f957f289922ce317801311663aa4b4d91c91ba922ce00988b3123e1f840908b8e923f004c459863b0d8220ac19a84470c5e405c4368ba491671b0441587f7153618b43f8961f0a92247c5498a99152a14744e147e18b5e18b40fe84be892f071458c43d78d3a0b748ed82352b2107fe249881681ff191c4c3819e8027004c07f81ff0d3a1aec414878b10561e0416f869d1446054c84941ff8d3a1aec414882b0f0207fc302878b25ce50dc0a08f7283ff50dc4f440138d3a1aec4158781272603fc51086b906463aa434e86bb10521e2c41587950f02181430981ff0026125c29583d720e63ad415c90a11c1e435224bd01f1df62a02009c6b901fe2884754861303221b7c3028581002507fe35c80ff14423aa430981910dbe18142c0869d0d7620a43c5882b0f02004c0ff955b07af26c49e98b4683ff288407f86b906463aa4302869d0d7620ac3c088291e3216c416f94cd0fc216c42ad869d0d7620ac3c082df166a04641de9209070e110a0f9ce0f122619ba009c69d0d7620a43c5882b0f02004caad8b171ff62c72009c69d0d7620a43ed878b1062201c4158781116622dc53e8aaf154a2aa416e81f303fe16c4a6683d307ae125c0094ea98d221cda510cfa101fe288430986b9064614bc83980ff0c0a242411790a11d6a3f5c7544e4f8252049c4a44a2181fe184c35c855d0c0a18e47838323144241cc7278eb521424526707823112265ba2727c69d0d7620ac3c088291e3216c4a668e4f05bd288607f861314413e860f7939a9e0f03fcb4c85451d513ad611b82351c56537486a4ea98d3a4a1a495c239247d0c3e11c90d081ff0c3c07f892b0d3a1aec415878105be20a43c587951d6a4afa495c30f125603fc34e86bb10521e2c317935d253a288e19d82ec925703fc187869d0d7620a43c5882b0f024f5c495955b168a5744a14939105de0ce45af821f0f222d62495c30f01fe4f5c34e86bb10561e5477d8a868713152c6ea40ff861e1a7435d882b0fee215c48b880b10521e2c3c0838927a603fa2b5c33518210c3e34e86bb10561e04187856b0d3a1aec4158781061e24ac51182de966b1e04af0492b925615147d0492b8c5a3752187c69d0d7620ac3fb8781061e24aa4e1c9c30e6d24ae49591d1155924aea848856861f1a744958b3527ae0c3a59ac63b066a1aec41587f70c5a215c22381fd1e0d24ae19a869d0d7620a43c586b906462cd45568bdd0d3a0c3c0a0855d05de3aa410f892b17e12cd634e862d24be15147d094991e0d0c3e1878bdc92571ae4aa392b68e03048c8f0449b8a9231321c4c62d229220a434e84a926b903fe022939d0b5e1a7416f81f52bea24ac1c480ff09361c022b5d437145113be2a495a089333bec59a4387829e4ee492b80bb070d0c3e1878bd080270504a1484ef09e212640d980130ad54b9ea1b8a248c8750dc52943d78b62190c1eb85e4942f285c50752bf94a64f4c51450cba57e070c8658be6a5c70e6c26642bf8a160afa96ec3312ca1115e074845683cf076c0f341cf81ce073a7d7c4c31f5d30be0169480860701ac61741498606052209dc05f027524b60c6892c844b013411252c1866253fa421c2b71085416e072905a83cf006c0f341cf8352073a754d2571d514afe51481cb14b9285e0e58a169f431b0441587810fee16bc7d08916a4e318b448b92710746151426a52bd823e295c9e98a2c9d1f1a0c7474c118c76111a5c2cb850866033c09a8c109397033c4e5529f8d1a0e542619530a53b1534ae752918aa228c206dc08701b5140e1d18916895316bc9ed84a90e0d03ee07d85030a1e311a93fc4f30b52131a938cdd524be1464abc514d8aa24532933c5192c1544162a88a6c971302ec5c44fd78a9a15245644d7f829a495c2508d7e91631474482849d116239941da8432971b4e7c722910489ff13fc7eb8b8c89ff142c27f8b8aa4a704644734a498a9a2922926c5510a9a292a924c507173539160848e44a4871a6c34e8b9aa47f0a3c3bd4ea5a0563a942209026a4230eec02a84d497571a7434c8baaa40f142ca8b4fd789f22e627b5d5930a1653ea669c62f19052dce6698b729d2f16c4a0a4e8d9ed63a3474b8fd6a3cb15348f2510b8d32442a8fac5492c1d479e2898c58a3cb15445234a498aa229228eec62f13ed47663178a1c96af15245ab51d1aab62c6a8e4c5490a9a2e328d4c32106f1466e05e80bb017e0d944b151558aa245528cac5510a9a293a8b8c54d278d19262318648a2b748cca788bf2a2af19d42e451558a92285a8a6c54914c1451e2a6855114253e762a68f9ca24f15444f9510b8d361a745ce4f1995e62a745448f19155d3abe75782809ee325147b84e65970a4e7a597c6370c5e2cba35fd44d0d7e046441581990f2a3992882c559093a036487ac5410ae20dc2879c3431589)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c768268c9886231acc18892950ded3a5628f916a9cf33a5478e8006856351f4a484233846639e41584f7da2ba085437a4f218a5e3404b704dd191ce4e7c20e852c83b307647908dd102aa3df2071c03701c549067398936a2eb15448ba50c38c66430a7f3c6b90a363f9a91fc7e7107547660e591d8a46b1a6c34c8c6ea34f0cec8d351d98386281a8e4c55f25590fa623183e8a31f18cc3674fb19f625a4a8a5d6a71ee9430e31b8b5ea15b034411950ab94a60f4c533448b891616a284ac50521fd424e0a683d0a09b091c5ae49cb9262272c0054f999ba63e648134a7d94fa317a823d5a109fd1876aa783490c3926ce4d992409ff7518c1404fcf87560ea462b4fb1838a070c5f64f9987e240a27b9cc8f0ac631f2798c6390bad3c5678a8fb09e530ea46244e078baa18625b8ce0716e13c9e98f85a89e271324abb4e1381325b026cdcd9b298d372e6e58e35064e384a77dcd79298e0fc474a80071df605ec7894f19a9963d8c1f88f669e0f52546cf4efb9e4e0fc4794496b82aa05644b54eb5805a0f12754c4cd0dae175a746cfcf279e36ea745c55d077d393631c85b70bad366e74582371d192bfe57f8e4c9607366c6fe40218042560c5814e3d8ab245ea6c2ce3d1b0a110472847798ef228aa700ce0307de3802703cea91c0e0ff48554ea987fe0fe47004e9fa16242b41f690b69d2700741f24e4da1fe39347154d9ba1360fd484f4d8fa4c24f0c1be4d779aee52ec6fa823920d135de84a971720992e4e6fa908b07ea420a5c6d4f5046e0fec83f4b75877e11425b8ce09215a0fec85b4b3586a6256258bcb171c112c667f08c7d18be13dc61b45f78bee20fa58bd0ad07e242c2585cb3f2c8e2d52312c62510ad294695a8a5129c638a2581c5170a0a31aa57fcaff1c520fcc7134aff87ee35da551d30b27be5292515ca2b21ed2a7e54a8141158d0e2e2a9838a95231a8475e4a7d848e2cfa528d49d07da3892522c0d1246928ae71583f121fd1d863b0824281970ea40654a239f3237721c1d291070615445128ebd145528862838c74943b39cc35985530ae601a4907847108660e2c50bc02d02e9283e359806893d312744aac0a307261502492d3bd124a25524eac6990d362f7a4e1c69b29a926c6774959d05bd251e28a9691231e452a3f1d6f70716598434187e285630ac437a44ffa9ee2e3a24dc4ff1ba90e9e2a6849a825b0e9c096491f8cea12e2459c4f911751f863188dd48e0318ec7494643a20e19b486a44998a92497a1ebd313118e430c06943238d0a3e1c96286f4807f1b6c36c803e863f191c9a28288854f152452841ff8aa2568209cc8070bd1028e24e968b01b100f62b191b88027004c01e80a30a0e2e7a051c0130a32144c28d8507007a1a7427986b918d2310c60c8d7f0d7a20ac3c080a3286e295a051c4f3063e0b7c08c8e9f08420f4202dc61316f900f6009803d0d725b8c00984f3007a141c28d805b16fa0ee4482405b802600f42799249273e241408c83a3291100f609c803d0026016c28985070d3a1af441587950931016e0098513007a04e434e8b150d7a20ac3c096b6807b004c380803d0026146428d850717b61a745df805b296d00f60ff85590026146c2838139007a2c9c6cd8c14807b004c0ff850701461a7435e8829229e227c2af86ff007a15cc63a403d8d3a00f20ffc1ff002504e609c8013054e141c289869d1b1e290a153c2a70026146c28381390d3a13cc35e882b0f020c8c309943714690c8e2ac869d0d7a20ac3c086431e624f6a153c0130a32144c09c869d054e363c52242a780261a7435e882b0f0207fc19185450c5e568209cc01302720a9c1eb47018d3a1af4414878b06760bb40ad894687af144c283869d0d7a20d43d488290f1620ac3c082dd05be055c0b082ef06de08d456342a780261a7435e882b0f020cd4349855d054e18f4b2283238a32146c2838c1309e640e44ea42a7802615ac0ffc5190a0e1a7435e882b0f021fdc2798c6505be0464938413980261ae4b19969b0147004c28d85070d3a1ae409c80a3002614642838bda81472f7401ec6bd105616bc9ed881f074607fa009c013054e2a7c5ba803d01462c3201ec013054e2a7c5ba86c1106a1ea4419873910561e04191803d14390c8e00982a727ae04845c942a7854e004c34e86bb10521e2c4158781257a0b7a153c323054e1a7435d88350f5220a43c5882b0f2a1e0400982dd0e020cec1eb470193122a2a191c2a70d3a1aec41987ef10561e04009901f06463aa4309969b189a5a5460643238d3a1aec4158781203e004c9eb8c55299e2b3a153c69d0d7620ac3c0801315620a9caad8b1e854f004c34e86bb10561e041538bf32d36407c5ea42a780262ac434e86bb1056086e3c094ce807b070c05c811f141e0b8a009c21b002618bc01e40a38d8220d43d488310eca1c0201ec323007a028c36088350f5220c43b282a70e030ae493e81f70486057caaa42a78e022c0a051c701152900f6153832301461b04415878105ba1b04414882b03ee184c3028b0b16021a642d8807513722c141d183d30079028e6ea86c110561e5453d9047232e2a8c0b686051e3215240518a99092624a2191ca912b5a2bfa153c2a70d8220ac41888350fee1e043b287a906463a9c42b8b09057249f4171815f04850c8e54d904f14f5) (ReplayFast.packedGroup 6 0x13ae5a68b6509d62cca129c25304a200ac06680d102ea5bdc7054a03aa0a251a500c0050ab216a424396f71cc90e2631c8446800b001402d86b903220d4410e4005871200124fed663252a0c32041c07b1845001631c86b90106016c297890904a628044fe83571c721c144428005015608b400e8d77111a11444f58ab7239e2aea500d3c113fb3b0438b91e08107280431c80830bae16dc4fe833125a927f6041805b0bae16dc12985b50d0e28742a98a0324c24f048a5801900fa27f2501c553255d020e0418a0186660602041c6392b3e020c19893810501020eacf805b0d72221404183571c7239cc127822d0a565bc43718a0081072214abb86392b3e452c041825313fb1ae42958ec10e2e3d546d08f3f047649cc54749e78aa2146c2838a3492171ae430993e889df3e743608dd510561f4c9e244bb8232374202dc05b1b4a004a1c4c909258107fe35c93c2830318e4348964480b7184c02d81ff2011016e0ff805b1212004c0c0946519f60e243028013097627b21c4c0130302519467d83310c0a07fc02d95970d7620ac3c089090c721a4416f92650c5e0e2425d8c51159112ee167822f0d7213ba0c0c60503fe016cacb86bb10561e0425d8551030112ee50189ec83031aec59e925c80b712ec27c850f0302016a25dc1ff0302451c3028909045e004c35c84bb059e519467d93e309de279a25dc1ff0302451c30284bb0c26242c09283a9142112ee25d882b0d761a642098a1a89771e043e984bb13ce556c4fe49478c5e282a37dc6131a0106060ff80130302184c34e86bb10561e0496c87d312121bec85f92c10ed91bee4f7956b13d5060635c850f0df6184c0c046fb8d3a4c920ffc61303fd1ade078828889df0c8470a41ff802607fc35c96ac83ff1bec35b84ef0c0a251c28a8b2f03fd251e30286fb09de1adcacd81fe8df71adc27786052e2653a435e882b0df6145471b46fb9cba1fc2277c6b7170613bc5838b0113fa07144a344ef97061bec2778a068df71a7435d882b0f022e0c37d8b0d0d6e566c5a494371d8d2d263028e0f0d3a1aec415878105be36a423e89470c5e2d84505821f02fe2d225c1d5ad0df71814b8986bb10561bec4f2949b15151bee35b863729d21bea5a4c66d1d912c3635b90550c0a2c345a481ff83fe367434c869d22aa2e0a6cecd9d0d792d265868e41140e15245868dd4940f181435b8a07169215449ae4e41ab5a41525a4c6990d3a2e9a586c6b7161a18dc28d8eec961b2cbc31b862f161a1b0482a88310f72004c31b8ee70c5e20a43c586050d3a390408c8b61043e564419c837d169200fc1d191409dcf1adcacd41ff83fe145477395a1160107fe50381ff160d415635b86052e2653a492f86b70c0a5c4c35e882b1cba477482a862f1515397631b8a849c6f2aec53f905513d51bee6ea95a11532145454946b78c26156400989810d6e537430286b700261ae431c86910ab221ac1908d7d0cda16942d486fb137e13ccac6956308851bee71b95150af2397235bc6050d6e15649d4803f1e62442c08c8687099a13cca2646b78d720c8400994070c721a444358885077a173437d94110d6d35fe8398e2b0476435235bcd7f0d6e37dc1e854118ab25044243848f128a0dfa37dc8850ab2004c35c8321280e18e4348886b09e6386488586bb10561e043ca86fb1c2a50d416f811f13ca27ec4f383d913ed50d6a08859d090e198424789450df15046337951514011bee37d86b70462244c1a9866f0b3a1be2a03d6f1130e00fc1c0540589b62e125c1d5a1174e14545c153f1819e05d42a1406f8c3a01bc1e98b72a7c31b6c14453d59dce37529e7c1b901a5280eaad8a02a78f184cac153c58d9a4f148c484bb13dd4f1631b8a808897154422553159ff64c5405e8254a7034e047c6cf8d04a94f0e309819098474d14b418082978f28f45e395f718454f0605496a70e194ef6ab68dd494e74ff470a440394b629cc1e98402a7571a5c92f933d8c664cf29d0c5012aad4d3604c8b3ea67b18dc54344df89be37527f2c66108a11b8e0478d771d821b8a26fd29b09bd28063318a008917122c4c349678c9626547f2860d12cd1cce9a68732a55f0e84ab88175019e10ca3a9d2130ea54a3e36c866f091218623a9d2c30509092e3a9824a9cc72adc4f58ab9255e2b0a70cc6870bae12f49474e038ffa4cf47314a058e46380c11a8e189403198407b89368edb280c502956b140109a6134876d2b1d1fd63fa8856a71f2b849b2d13915ad4c0e123930328ae4d921ebc63b07ad4e2e5568aab057e2a9a9c2c64b27091c563178714a70b1834b43537da7ea0aaa32bc3530cad13d659f8b4b09ea2d529bcc9e50a962a129bac5af0b622baa9b8d2a710e540368068c5692430ebc4904793838e1e4a4bcc35306aa25e49b4536b81322d2a7e4cfc918994d6663e8c8f09ea317a9a6c5190a0e2d0a993c5190a0e2b5298fc5071689122e245916ea62725dc5738add09ea2b42986c0f509214b9e9cf80d909e659fa962c0cd049d4afe2838c68a57b0ebc62752b794ea152c64752b598be153c53a47438e86244294ed44318754a1e535854b1909403e8079500a4e31544538526196fe10ccad880cf026a14f2863cc4518b60f4c60749cb9396269486352498ab216a2063cfcf018d41365db8c9c816731cc62b80b31909)) (q (ReplayFast.packedGroup 6 0x1a4431c94792dee0b441ac83730abe088a1b9c5570a761d3c47d853f19561984331804d12590b460c0805b26464b6c31f855f007e1ae468086c11056202c11186cd074e404c89d85b11386189c12385491685088e01f86b91a021b0441987ef1baa566c8dc8b2e83030dcc01e403f8c26088c02d8e730d6600f41ab803f09e6256c1c4403f807a088c02d86b9000a100c360882b0f2a060401f83570ab65a6473996f1064a0b4401380250ada08b4ac58e150672234c19442d1876e0ef435983571ce61a441c488fd097a0b42201c05b044639cc359803d000a1a4435c8357292e14ac1c48017005202dc9f58e7b09d50e262ad838912050e0ea2985731205088e0ff803d84461ae4309803d0a5a0dea01ec03d143a016a168c5cd0d190b060279314807b088c01e82a789e60dea01ec613000a22a435d88330fde00f4153951f05a2497c317843f180229dc1608c9085a322a435d88330fde0b44a8f88310f7225446508c3922823242153c03d0446184c31c800500b61ae438582a7074622a435d88310f72218c520840313f50a9e454862f2a0a29da01ec8a90d7620ac3ca82230c26001415385b507061db401e83a3170a239a3b6ceb10a8a1db45134383844618e4002805b0d720e0c385c447007f0c9401f42a78c72175c1c183a3000a22a435d8831100e184c01e8eb127aa453452f85511d7a0a9a01ec8350f5220cc3f788310f7220ac3ca87810c5e2f1c01e889d128e45044d88a60807b18bc432803d17d50e0e11183b7000a22a4309870b1d62156445486bb1062201c4158795014605b42a888a91dd20e0c516470b84460edc002870a928f20d43d4882b0f2a1e044d88a6e913b26c452b470b8ab2028c0b6862f0e165414516480d8a5a24123b6d1af07411bee3b784eb864a13aa2d5c50710190b466368be5183a3b9452d422380b60b4411184df943a4f72111c2230eda18bc3098fe084471db416884df00b61acc002889d0d8220cc41a87ef0f5228743178c4d0446292a26fc54d00b60b4426f876d143a280a26fcdd509be18f4360882b10521f4c4a3869b092a46241d185d70b561c1a168c6b905a21bec5004a038a1613e43178c68940322a400282d10d7a20cc3f7882b27ba28049ae889d14065b0c3178c4d1d5a292a501ca432936310a500c8a905a21af49ee935d128e280c30988330fde2802501d3dd27c618bc53b4a018c5e4f8c530803d1479251e31793e314ad0b46454800505a21af4414914f09e6154c3e096351b7e478a432c62f17c10b4626f82d111521aec41a87a91062201c41587950f0218f400288650c26175cae285ab02da251c5019171249a29248ca96ef1d7a2802501d35d113a1c2cb6149478a9a1aec414935d113a1c2c4a3896b892a1c1a432c2d10db622a435d88350f5200144b58a0322e221948ca4a0385a21b6c45486bb106a1ea4002935d113a5b0c432c4df10ca49ec2af82b70b4a55bcaba8ffc940326c4521496b915215341d186bb10561f4c3ca935d0966462444e8493128e46bc49842d189be242431e8f7905a2184c2eb943d0d720014309890929fa33ec192852b2d1e28ac7314947914a296a168c4df0c7a24244a382d1269e53f24a3c28922964d3a44ec62f145a4f8c5ea44df8d72251c9ee84c7113a137a4a3c639000a1a4419b8c50913b1b34a7c8b3c8edb497c34d869914aa4d9c620471f81a247ba321c723140a37ba277c6871c9e3e6a275c6872bc508ae35c84c6800b184c1159583000908ae02d8005045639cc47a835709e61ae49f4895b0ab20e2645a85a884570014115958286f739949cf890507262e12115c22b06f6156400284f31d110dee35c819106f618144b5437b800a08ac279965d1cc908ae35c93e9000b016c11584eb000908ae11583738d720642165c55b06662272115c605000a0b3c002805b09d6001431c8691071215146be800500b608ac16584ef05a6020415b86b906f614b48fc837289df18e41bb8fd287130e2434b93bc8713251c9ae42cb8456156400286390d2235f402d800504560e241bd83890ab20b2c4f49347061a08b4336802b1e3e05d21c4c37707110dce87f8e2b0e3e0fd4321422b800a0b3c0028da900b60dcc27784eb0d7208ac297812f0c72175c0019343268e360c454876c8457016c002837309de1a4431c89090596175c116822b0aa635f23b6c6bb10561f4c9ee943f0ed90dee1bd86d90bae000c11544ef8d720dcc02d8f310d0200141ba86910d0e39fc3448317268e36a40978a070a5e360c9ee946f05a602043368dcb0e3e2dc45c691dd09bd0dce1b995770746001435c96f10a5e016c6d484eb09de360c9a396e0928f18dc50144efa7ba137c27789471e4a55b2498ce0b126214f21b9ca07230e567c002805b059608b450086db06e60c3433692950b49281e002837714031a4431c8c5089d7198c71c40058c0a0012129d40511cd0016002949f00b6094c19884eb12d718f419882892582006c72692212ade5a0a01fcf311de200fa2bfc57f0bfe5b92275c35106f9094e129965d000a1ae4275471f965e4f52275c52d1cc9094e02d8a1d000a18e42ac86b9140238641298f3109a616d45c242538d7218e40028a011c32094c78988a90d7620a48a78639229602049e085592cba27a495693470abe1674337863f29be13ac38f896b1ae9) (q (ReplayFast.packedGroup 6 0x361c1af91db03520fa243ac63322e23ac45188bd912b6300242dc11f13d9205e2a883a30756205ca8f925324e5205e24e890511ce205c2798119206a28d23b6c633202e3ac43b647c381ba004a338d25f0ce2504a3d8c3ab2c41140e28188e68e9b0eac6054323899e21246c984cc8193048c06441e983d20c8a39dc55513d1028e2aa80a2876b08e41da470981221f0a1b8c46f06e1192619a904a853f0a7c324441b8aaa106a0d0c0e703411bee32889628cab0d9c77f457786a24142287c33510b512d62a784b4876b114c3d842cd8d420b32112c3b5044913be2aa8f9f273d0afe50b92ea82430fc46ab40dd8242037415f83079c720d44331821c857f016c09080dd0d720afc31d82cf282e3b0c255835506a624dc4ac89790d62186215fc121060e037443a865106661ae45c482be89d7411c6ea430782420374183835510d60ccc35c84eb0d624cbc15f44eb8242442c06e8557060e0d5419c886b066647b40b684830af64a044744483a81e1bca1c4d24b10550c1e43586b909561bd433c8306869f4e34b7c430786662e242ab8e02857f0c84474426b8a1e4f8a06ec0dd024209ac14ec35110e509ae35c96ad01bb048402d826b01ba0a749c39419057e53a4827929b15110afea0c9016853b048406e83512d75037606e826b00b613bc99e94e9209e568453d40dd90d6048435c82bf01ba09ac14e8339060e0804b018bb315e50c1e53d8a831e121bea14ec86b09050376090826b00b6037434e8ea7292624ba06ec86b02421ae415f86b900b6048413581fd10d6120c1aa835301ba39b441586bb09e60a741a78618853b5264b1640dd82420d4c1aa886b0d72016c06e832109d613cc1a7963081bb0d5443586190912037432886f10ffa169c190830681bb12241f5941d06aa21ac1c48da906ea1ff482490011d6e41dc838857700c20a7404380dd034241d21c4d28f06421cec1c444838d72048402d84830cc60c841bf44838df215dc2bc87fd251e46a21a7c559090509ae090805b04d60d3c9c39419271e5484a0c925f0d9e1a643c4955b16b10d3e02d826b2a420d3c99e95a115350d3e02d9521069e1a745848ea709f318dc423434f80b61af441587812ab61c22135c121143a1ae4090886b04d60afe32b86550f2226543258355116a0c8449d426b80b604841359127113a0d3a135cbab04d60afc0fb96f909e6436a15fca09263e5412135d1e5057e09ac27c8e6b217d13e65a28eb916710d3e4f98ad71d722b2a15fca19171e3ae45cd426b9412291c52984f9217d048602d890102420d3c15f826b0eae405c5748afb0a9246ec6ea8d2d023212fe2798ff084d7321ca8e826a857f0484480805b0e9a234c0fe8757057e16bc7b584be857f324415f8c60869f0484480805b069e547c574875712910d3e02d834f0eae405a1a7d51f190e09ae3ab8946824309ac090805b069d1db6b27925e84d704843b6826b120213bc4fd8ad315f6256e092897d274509ae480812100b61ae4135895a8e9b240402d874c92b7016c3ab8a6d220a1db49b38c58929326bc56f4947935e31d2496ccc51a7608ec68949018242065c122925510561e540a1c143065122762ac849d116250144e5825290ef4d4c7ee434f8d7209ae198863b059e09aca69887306420d341a783d70c321934243866e8edb0cc4608470b8a324afa35fc32111c909ae2ad942d0c76122443985a51d8622049b4412180b6048413590c3209e405c547426b824209ac02d86bf2c3a45f43858a848d7f587492a882b0fee45f4a6c8a7f2c3e2a2a135c12100b613bc44e412180b6048457886bf0e9a15741998b5f03ee430c64d955b048e1e1475f877102da57a4135474d98b2153462c91e729f11afe02d8121220a29b4861899088ff221491588e68243016c92a882b0f02048423f874d00b61db492a882b0f021a5ca6c855d0666016caad8abd0a361afc576476da4aa20ac3c0887688ff048492a882b0f021a5c23f925f2ab6449a23fd55b267904863b681211672506423f9511169d11fe92a882b0f2a1e04199855d12020b7c08c849d17120664218816d08fe258a3b6d4190ed91d36aad874c90ef556c43b4903a71a0b72469cad3057e2ba244ed33d24aa20ac43b961d150215343f84877959615349d548658036363a431cde907e241ba3b6c87714111d36570870b8a924eaa384d43714111beea1b89e489df18cc80b44eba0e6147430c44ab866646a221fc74d0e11100ea3a91f487130de4a0e967b085238521b9c3ab1e510c1e2148e150462332c157928f06f10b4676982010e2d094616d839e8447024404a853e83db07f41008a8883030ccca3c405b8c0a001201fc91d202900163098004807b0edc1de941f11fa30bc4a489a2800b00fc01e80050d72016c19a93d72d322424297832529fa191c0c9964880b718e401e822300b6175ca0f84ee80b7016c0c0822306ae094435c8005064a0ef403f83b7030200fc01e805b0d661a44a0f88fd0a5a246c2e6802b03da4a7c188830707a1088e35c81810c72016c359803d000a1a44a3c82230bae1becae24223807e001401e86b90302016c359932f2dee340436088290a4a1a4431c947912120d5c12882d106b20dcc3788223074e404c7eb90890d3216c40fb854923c21c1c2558b368447001401e818100b60d5c48486b3265e) (ReplayFast.packedGroup 6 0x25426c4cce11b1230526c9cd8d164e33848b08c149b1f18c41238f0d05bd363660c8ab90dd30ae43744d89802635ca6becce10c2230526b9c6111835338e648953519c230541a08ce304c21b940f7884d10aa1e543d489b12ce249ec51a8245056e0964593863d12d1338e6488c170c823062670cce103fa2ae2670cc91182e337e2d682dd0f0a1fec31985c4992318143058c908dd307dc37492d12ab5324655c8c1b182a01ac8be8c1c97272e4c82083ff07e637ba630cde720c60fdc8344c4d802e5c42619c62f28bd26c63d487890f3a26c2611cc3b06822f225f4c209040e00c257fc31b0d5e0c92500ce8505ce3b124c9d5bf0a792576559834115f9246e56e84fd15cd22be3098639115e175c03d93450cdd22be91492d30cdd21fe6198c3b0c8230da0cfc19f033604244ae4671a71a072c32ad5092a9607dc58d441b88425bc21c1c9930caa07145f44229a9de2ce2093cc010d6a049a112c05900a62012093d3d70b7e506409382250b7e08a425f8549271a127420d85fd0706538225fc671097e3752114d017140108962df9419115d049e2df8127066a0ccca0c88af0c1a1ae41928119044a1e4493994e0844b261c08c9309085e13cc8f041278452130c3498c010d7216fc09383250b76089409484c9074604642ae860d25f20f0c1c88aff11e2405ca448ac0844b04a48b7807f016e0892093c1270d2621fa114cc010b7e1ae4611822901ba4f5c10642298aba133424f81290d260c9414a82292692246a611c4f30232478243fc0dd27fe21fa600c6bf00252fae0fe8ef497cb20fc78d4bd990aa397a5eac1f7265509ee6b994ce84e71b6c1cd8ba1176a2e1c1e98aa106620c7419a86d90c3209cc13d906f17aa426c5c4956f03e52f5611b82351c4e4d14869427b97422ed41e98331063a2a84139906f0db61b642db85d721e208bc34383a921362e5411b8235099a389c1ef90d284e709cc13d8db50baa434c771909b21e208e42208e27245243f25e7c201263902b675083e080a3014405692a1115a51e2597d03b277d09be137820c940b02f405d835a81f703ec8bb47518c2201aa391c14d029e006405d916e89bb2cbc3918751046a281426e8dac8ea337bc26e8daa8e471c8c11d82391f1502beb708751179e51fc0574bcf8ea236246c64a7794ee3eac74184411f4d29de0ad8a76873b0e748324b2f965e13747c78f951b5d29de8108ea30882407241fd6852d7d119e41f846714ed09a615c826897970e7c9754bc78c761ada5d9cd9702c6055c6d94b898552383c13f4b8380323ad25b0ca9902822b5235bd2130d6e02025a4c08101e616a25a1c0bd26312cf622886c50c452cde775908304c6437a597ca0520c5244ea0e891323652c4e7958ddb02aa3e12586c3e707ca02fc79748df9792237c51f456989b604ac47e856896134c2c9ef86f2960f0f9487f4a7d804214b47d8902c90c7218c83649af85b2468214ac683135d0186030829492f701f48b3897a94ef11cc2d24a5f949a431c53e934d1d9d1d9e51f87671661296e7c183e727be414a3b3c2b90eb50a560eb82950ecd294e74e8fe31d3a3a6478b4a43865a5a7c8d94a419cf2360c1f78d78947b3bdc8fe96248b6f18f42db82070bad209626d93f68f77153460743dd8f7620920f3c6b30d2217341ee40038c72000c0f3822c87374c2c49a83e5073614ea313c6af1c7d179e2f38626910f1a84a8088871d7928c624e86932a3655721eec3bd097a0edc1ee4187a33e061a516ca75024a317a515cc5b024a29c2513c12515a1286e59f81251419285e31a947a941701ac5e54a098ac61a849ca922e940f07f45004a038d160b5c16c8849099e24040954a0184022a2a236c6af0d1e11b4186431180560b5c18849e990963b524f2cf191e0d16f600a85bd0295277685386e6877704a41dd8f9a9397147c8e949c38a92322a4d7c6870d164212490c54d124125f61d593ed11dd25e631a897889ef125427b950a92f3080489547cf892a1a943e7495b88fa49e24a4c5490a9a2cda3a6c3af0e99251e7b98ca48807100c7eb493b99c632a466f883919c124be2a68bce9203387c44b48d3a40e3f2244dc3e125fa11cc483487f90ea2772090c1211ab921d60178f00902f0b7c972832a8d7f1ae43e182cf0d7e137a3e1c5bf0edb083406e44df84920a0e0f7942e8493205c124805b09be548470b805b01ba092440b84df2a421db41418eb118ca294c63a91c10672497c3c892348edb2f744d78be689bf092402d84df0f8621d48f28551143a29b43b6925490eb1f0c40b8e17102e3ac4124805b143a31d240bc05b049218bc6388b1314d11db6414914f10561e542b2cee923c6140e0b68e7689bf092406e805b14522c4c5ee44b982f20b7a1f4c8350f5220ac3ca878113610b06160880486bf0ebc25c42998132222a124c7c304920a641af8a1d229a0dec27986c123c220ac08c87f70a050d7e14c8633237619c408c83a311cd0a6612487c309be1f0c31990170492375450e8976849318cc06e824907d21db482788af0aa207d440b829926fe4f6a14cca7711361a5c7fe834124de295c6c3835f23b606a42b282992ce90fa606e824907d215449488a2d0d2e205c9ed43e98c663ac49b1925e849318cc43a90170eda413c2a8854d249a465443f88830d2e3ff41a0926f0492)))) (q (q (ReplayFast.packedGroup 6 0x5547a1810b123101ce80580731bfa02d45384073976a427c0758ec500e6110484c407381c601cc84d40e381d63b1480580b52142038c5da909f0872427429c8feb02f6068c13a816f01f2040494a8f9684eb1cfc3e6827484e303ac1388ec4816b120476280b5213209c65da8441213d02d65ba900b01e242442408ec5176a427c1cc909b01c60354026841f087242741c9853907823fac26481a31e8602d413890a48903038c075840688af175470a440b86720da482d837f1271101e8058bfb1bf90e6607180bf1a3610442fb930a81c7038c5da909f2146162c80541a1883a4aaa071d0a30732426c0718ec503422ed484f840b176a427c138c4412dfa0e4c84c41a1a14a068484880f116e906860438063176a427c22a8b0301aa0a4c22b87c90f56482c0d8895e81c70e6484d90a3080e42745da909f214610d484c909d011a402c076909100c62ed484f8b0301c6068484740e380a603b40758bb5213e1204071827119e5038e6fe8e1501c64122240c71b0f9a21c2203cbb5213e115458180d5080e1202438cb03176a427c22a80d50901101e0758063176a427c22a80d50f922bd40769091017e0a4c14690a5211e10cc0178f868733101c438909d073231e46fe80f11916424263cd00b18f2057c7a14c8b85265bf48524c7980da02ec63c4871976a427c438909101da10e47624c79909639f2438cbb5213e0a4c85280df10e1101e5da909f214611542038ec501d603b48488c791bfa01745da909f08aa03543e48af5a4162bd473e4c7996062ed4787909e880f101c8054c5ba4162bd63b78fea881710e484e4407976a427c05f84410872426484e840722e642842058af496072ed484f80bf07d62c0c85083f907e6426497a909a96072c0c05f8c5b080e426262dcbb5213e0fec6fe80eb08823b12581cbb5213e2c0c84d83ed213203ac7628c05976a427c05f84392ae642725fdce7d02be4a5c7a14bb581e62dd605d8dfd201628ae73e815f14552bd60b28dfc94e305948504a2b90963d0a4afcfeb0ede3e5a3acd00b1bfa39f40af87591e8524be35594a5262e1bd23f2c2010fc9100e0fb90cc874f100c4af892f1fae1ba41d3495f8a8a4f749ab895f23e9270e123930092bf100c1009493074d1e4e60282dc88071e4c4af84031055257e85d86bd0d3615342a48c3c88071e0485d82dd03de016c201492f8a9224ba4a4c1bd0bfd1e4e4a493dd0a8a4e9a259c4131889078657a8d73096616040f08bfb15ea257c5da833b138633845b144b383c22fec4af8bb5067629c42598c8b038e1e4c1b6816d0f461e9c3c087ef05be04649738a2a896712cc57a495f95ea257c5388b750a9635ca5bacc9f0c5e257c4c88a7096c71b3c3ce884703de459419482b7048a25a24afc95f19461acc57a895f194607845fd84b327ae322c2868c5a95eb2d8c0f08bfb15ea1ba464f495f83c22fec1a08ce316ea0b74b2f92390efe1e240b6914f18f2257c6454b758dbe2dd46b8908d278632526b8c1e117f60d046b883290f3a31e46b9c4b3191535c60f78ce3056e091412c8b6312d22dd2671c1e117f60d041b587a910aa07845fd834106d61e8c3ca832b02da338c67086ce99c707845fd834119c531e60f08bfb10aa397c63c495f92be1b3c671c54d18b639dc4ee4b7583c22fec1a08b7492bf09745b184b389660ce40f08bfb06760d045da96bb194512ce4af8ce30ab61cdcb4c8c9501ae316c09182df0efe48dc194824512d207bc6b886330965338e4af8c5b14e2153c671495f8d26257a5bac85d14e1257e31d81e117f6314442e91ac830f152c08f9437038a061a48fc2e112be1e1c2e488e98fae247a0d0c28d034112ce2a687850f0e1fec3eb85c90cea0d7c67584b283c3078462d96a918f107864748ce103c2270c8dd41e191d2078464a8c9f29322bd20f0c1e10aba1a4c64f8b7528e62d8a5bac1e105be46f45ba4ce18c5e327a474c8e9138604640918c5b11ce4e7c2968af50772138464a48e983c204640918c5b0d264e7c24e851d11d107866b98b630c6e49c40f08d7319c22d8a6b9d2710542316c671d4a918f109a61a0826899c3556c57a4b75848e465c194816d067208742ad8333033603b43ae82cf014d23a62ad84310bfa50b419988e90ab633845ba86c925d133869ab861896eb199c8184a33a1e62a4a39ecb7500d5137685b90e104723942230c123023e28ca0beca1f024a2e5207ec4dd1aed02d60be80fd0112018c2308293016a1cf40b74c9187d62c348fc83e51f0600b40a68e8c92d318ec4b44c1d838a152c2cb4c1b80364ca260ccc191836376c1f98ddc98370fd41fb9042983340f46ec83ff207d305eaa18c1395de07dc5ae4bbf83de016a5bed26323b52c9e97f82de95731a8c175966b239928761a195de8cbb0d2442c4547aab60ae48a9450d8a8e048c286865c8d8f1b1c72f4699943a1a645df8c1316fa2ae46488c17183216c471c863f06a230544398b26982b18c47e24c139afa306c34c8bbf1f420372602c1ef01b928d61a493ba943b30746be8c1b19c23054648928d03de00124a8cd8f25ca505234ccce1182a36345938951180a5a6c51a8a1d1826152c6b98c1919221a6460b4a1d9b1a2c9c6718c1d19c230544a88c052d360d9c50e8d8892a330646708c151922305c6c98a350a9e184460d86998d32) (q (ReplayFast.packedGroup 6 0x1a4431c8c510f9a0cc4a02832511bd000e348863918a203ec46d86110c2618140f080c300060f4c94e86b718fa15443178105169631f432087c8820b0cc45f1808393621b3a001c6130c0a154c1cd861111b603ec348863918a2000c082833104a60c944da80831c4d041607d8611000618e446d86130c0a0784061855307364f045b5809904a626d409940038c7203ec46d86110c2618140f080c3000604149e08b670132184407d8af90c2618142a9839b11b618e403a82530267020c6c041058c2203ec348863918a20cc4b0a8bfe8007184430286130aa60e6c46d86910c723144001833104a65014192808320521d247ad40038c0a03ec30881e10f2616c432085e5100e2144401880b0aa6000cab3900e81871e4c53a8a3f14f2296475e88030fa6202cab58c33149a10b48e488868007181407d861103c2184c46d85530c721a4434186870d16127423380030186175c0418105080e29d451f8a7913f21d8c39f864108f2198c45a8e4a820b181407d861103c2184c34585530d221a0c23380030d0e128c24e80c327d618e42eb805301060414252890900ae236c39685370b4a19b43ac85a309e6559c1d193d9092621c2082c687094612749f586390bae014c02b89090d16154c30986910d06119c25286050c22236c07d8c51235a1cb429b81750b4a033433695c28187127446d86910aa65c04061827d2575030e3088613093a14ac2ea868b0aa6184c348868308ce127425184a50d0e181407d861103c2236c2d185a90a6e11e4914886317d2041477d876280071a2c2a986130d221a0c233849d09461294343860501f618440f088db0c72000c461914b0cde11e424389930b4615d429b89bd018626b49e087350baa04cc41b81048e6b18e446d86050d0e1294251849d0006230c33784872296154c4c985a30aea26f406189ad278214dc2af861101f607843c9861327d6175c02b93e91b061cd24d6c63917d22424b13956f0bad264e302849d000618e4461866f0c22471a46dc1ff0fc718449e141ff8c721a44628833322c2154c9b0857328a6121c46d87e281f71a4431c8c5101f60ccc00981ff26c2514c507848f248107fe0ff80fb8c2618144c9805b03de1ae44d6857311525be494680fa935b154c4c986130d72433a4c9c49d1326501491e49938baa016a4afd3610ae64ab44e982529273595c02d4919986e0f4c63e48d3a5060c82461c605259a2424b4f48b5a16a44c411b83fb210e175489248ad85ea0532451d42b23460ea434c4871a802297a431c08f12e23bec451483794821d8a001c2a3000515e62bc8357116909a612382688f9b30dc5988ac30f9316c460a47ab864a3b822f3c5b10c5e179c2f247938d3e1a9463f47778b6a175a3b1d3d9149a296420380ca8eb31cfc39692c502e91cb66cd86b71af104165988a3f0132303c31c872d02091d260af8e268e7f27e420386428e6b016c2eb81e127b2296452683a3080e3e42396c019005a4d449f5471d8cc209c2187c30f1c451c6e5b5834116411ade0f08add07a62b0a342c2371185197e7538a7b04022a6a2fbd4e115e207dc5af458d982e34222b4c013063a305c70a886315850c26184810e8903300c64981c714f1066e0cd875d1159115e0df8364887f011c0cf44398c8e067a212c1c7241a1b0419c96811065107e0278109031204aa205c21f0075101e52c83d3147d0f06469935884eb38bc11c90d684e326b471741a7834e09d462441a784e2301c0d3860b18962b241d5827a87334c6c35b42758c22069a138c617034f313c1d39599034d073e92a882b0f021e4a0d3d25f0d3630f20d2d23f1d7905ee9dc89bf1325044e425814b022613420b7c40923f105262b9806905661bda086ca8d15f2305cb73410b9e6a3d4411d8d948203248c81240f9906e416c3bb40ed99f61cdc02340e3892215641df40d58ec61fca05ac6190cda115a01dc03b2015026e097812b021a133203cc107123101ce39a816a807700ec0398dfd00f23e5c0a991791e8501e60398dfd00f23d0c0b090a12412426404d8425213e11049098ec4813700ec040407980e637f401d807880e701b4203815f1e8639f4039809b016a036409740b58376041c0a68f890b19026e0368a2a80e701b43b78e7c807702dc05d80730d0a402c04d8ec501d637f401d817702be1d647a1804f0ad1026e5da909f0882301484c403ba016026c7628bb5213e01cc01d909702923e5c220909902a63d0c73e815b02f6428201dc03b21462ed484f8073017602d40e78369212203c473e8111029502d601d90a3176a427c581843e81372ed484f803b2146115403980d501d603b46fe90912016017404d8149212e0da414881cf18b61d2204dc0eb1cf900ee5ba803b04e2426201dc0732016042c5818bb5213e035407c8dfd01e203ac02690911d8a021c08090a11d9a107c84d806308a605bc05a817b1e8600ec071809b0e3a102c3d590970526197c852417b883e261a05ad00b01f237f402680eb1d8a0404850816f083e03c40398b0302f6052405a8f9682f74244805909706fe1cb20b7c17702f605fc7f58f4309923812085c1a7034a425c0a48f968203402c03986890d0a02ec68d815b002a3e5a07cd00b01f205647cb40f980e6044494a40e380e61a1434580bd1a36095c12d8db9211d02d690480731bfa) (ReplayFast.packedGroup 6 0x147c48283a3138204640348e21151d1f3e4be87938c2e07fa3b1c61503fd14260e586c680230494284854b1dca0ea400847618cfa3a3a3accdb517111d3e1d4895a86bf15341af44318aa610c2225c63708951d263498e3c8e7f1a6c464472d8a2e5a52088c111115904b623d812c8dc7085c5c6409381261b8a351c6b112cd122e024848a863f108418f422386665b6a01fc223007d19de2a9893087af0cd41eb465d816e466a30dc11f0a96554a22ecc9121fd0c0e3088aca83ff1a640ff825d156e0e9ca54425d8d3207fc55d825d03ae15741818aa506661174562865d15260c64977862b0a92282222ec303154a0974a4f806a860707fc55d854903ae1a640ff8abb1de62a4c35781cb0d8e2b14035825d2d3629fc28094332cb507fe12e8303158a07fc035430384ba156c0eb868f0606000c3058ac1157e4dd432089510e6e29fa181c25d0ab6075c34c83030abe168c28f96a9156d0c0e12e8333154a0d0419a86990d421b9c42680030f0206ac77a82dc85db18440d5425d84ba27ac55281c306062b1408f93c884bb27ac12e82ed156d097612e8303158a27ac0eb851f15761a6408f93a107d351443f5425d87d22aec0eb91d3152627aca1b877f246e1e143fd80030c1606ac55f85ad299a124c22e825d14fe2f3c1d183c9105d09761818ac504ba065c1228ef888bb000c47843e983ae474c400425d84ba0c0e3a881d684bb09744f581d7158a0c0c54983192c2a2a92181c30300062aec22e869886071a644f583e90c362afc0f782dd0efe06ac2d694cd092621d455b845d06062aec1e4951b0785186e30581d688bb059c4f543e993d60bb62a782eba9521a6212ec1d70ea22b1417682eb04b90bb60eb8751158a07bc4f58ab70d320bb43138abb023e4e84a7587ea85db075c55b86990c162afc17681ab13d607bc549830305ba16b43c287fb0b8e0e8c4824303956e075c28f816715750bb630881d685d727ac25381d703de1abc30886cb09e620bc40c425d8dbe075c12e833914662a9422e92f684bb27ac0f7812505c21e240eb860b157e1a6444c8495157619dc00181aa83af09740f78ac10c5e2b0c0eb884684bb2b043178ac300b601ac0d58ac50b5e1a5c92a93db105620a41d189b9105d075ea1781ab0a92000c55d41cf984a30ec51f8bc9038e1b1a0d5c1cf0e5a06ac5c081d717860c643a482dd233a534c43387f283af2af43a781cf06060d0488d8b2b11e22d8a0d5c303069206ac5e181d70efe0b740f7825d0f1a1e541948245032e1cfa12ec3030eb21cb20ebc30306921e2ca14869883570c0c1a486a3039e25841f486e50dfe118c3b086cf0ec61dfc3c0878b246e1e8c17682eb228a3ba493d96cf0356075c147825d0c3659d23b1c303203e302439486988ec30d2435187a90f121c3c72c96ce87d30c0c3a7884d10aa1e043ca87a905ba451493d81ef13120fa23a7c30314721d3cb0a8bc28e9f1cb43a782dd0f0e1fbc3bf878b14720c0c3b08763183e4e8434c4763a3a613cc4e58c09096a1a623b0c72d06062e043accabd146a182c614474f94721cfc181874917020d240f78197048a0ca43cb919d286d1d260f78319157a182c0fb8b2b059e51940cb864714e51cb61818c2d251a07bc1248303185a4a340f7872d01ba2f0a39fd5d516551cb61818c2d0d2e1af441a87a910561e5494681ef06823ff493d8b7d07d3091415b873e839f0c0c0e78bc306821cb461686970d7a4a347fe91db07d207bc12282b704b228e439fc96916551cb618181cf17860d0441696ed09d318ec1ecc33509d1073e2a283d9066252840e78c2c87b30c0c595872d16561cfc5c08c2b06060f64aeb87968e7f153460489cb146d1cd680186ff108e463423181a91bc5073e0e783028e5b30b4aea928c8e13190413046738b621f3a2b9d655175109ae1d3826b034d15a698d8bc6894b36d48a18196890713141df446794061a32232c6332375108e92d82dc873707dc92d955a871f07bc124438b9eba1b247b642bf83fa0ae4736876084fb0eacb69420f834e0e9c06441a58aaa0ce49cf8119093a13342f8816d12a904ce5f193c918fd030e4e0851f1c8901a68c580690cc24d82034c5530ae601a4341853b294a4d8409980c32b0e108c005852a82934dac52c41338ae6154c232846b0ce5030e061936102664d842b985530d0614ec26d92ea8187561c9b0898d0ae6154c0a486830d561acc29d89290bfa24d4232818b1dba274c21981a5041e000c061420f8ae61a0c2fe94531171030e06185730df21d3c15282af0c76083c2b441a5913e415a0a4d361026701a423581490ae61bdc09981b70e1104ce9b0806908d60e2a08bcef709be3b4a061c003071e22742a9838f01864d82082c53f0906128cb7e40fb933e54ca061c487091215cc1c580c3036e3844295958681870afc08b400391b6184430980032b0e257c29540038c2203ec30281e10c26236c348863918a21e4c061800327b204cc863929d0d6e24640d283d30c5e04141cd41a58c8218bc0d28331184647ca0d2cb3103ee5bfa099c6110c0a03ec0f087930266236c9ec8613018609f431781a487374f64ab381a5a6ce1e4c6318c45034a317a13ecc5f16323532099c61111b603ec9ec860503c2184c61b887f0b6218bc91f85e48007000c30980fb0c22181443f81e111b6))) (q (ReplayFast.packedGroup 6 0x474c2d5812f1b4214445c586a7043e21c46c88913069258f22d5c27d23a616ac3e08b0503ee0b8c00187852a1e2e6a3e0c55923a62e7c40582e30f0a1fec42b87c0901715648e981fd0f8326045cd45ab8ab209f42d5869900ea087c951800308751e960e295408e9b1844637470bade2261c26a44e589ca182c30b827d8d32184413e46e38a9a07f431983af123d09f613e8c6e887707f421d45cb851221dc13f44e58c2e1392289d21325c20a22272c5d90a261394289801d00fe474c2ec802f045e00a434c930b07ce4f7c8fc8f8321c602fc44b936916e2184474080a7041a1b8c6c244e58216007403f91d30d320ccc34785cb26ae13941df939f0d8a03ea2e5c01d00fe474c017822f0aba156c74085cb0e0718441df45cb88a2184433688751aed144e2ec869907ca155c199868f26ae03fc27283bf2a664e7a272d2f908a11176144804b223d0de619991d30ab64ba40cc8827277202ba170c3d30a0a32447e592571ed1042e272861705c2042c4828e8085c30b8422e861109ca0de40fe8f5f20e6241425fcdfb2799117630b84e506f21b2c341894303fe117428885050a2e2b1c1e48ad488bb3d7c4c387791f063c0a170c6110c2e0b844a191d3035612fc54d8ad707a614140a0845c897f184430b81ab09ca0b841bc86cb0d06250c28987a50792534c25f812f0b963e0c7c045138c22185c0d582e1128645ac8e9851317362ec45d283d30ac6141487f930b2211144e38582e089cb184427286170356250c8fc91d322d6144c17094d30b9708342e58ad72bfe2d122e5c3d32129170e50b8b008b570cc4a5044e585c216b41d1837905be13943c287fb0b8616fca69933c8a274d148b3920306fd133e58b8e0107fa0fdc85443b187ca0f9c01790ac85c3184436586830216133c289837912860b8412b8a1715d60ec4aca45138a8a13341d342e192860b84a698a8885c3042c1bc89430a2607f417087850ff6215c644851303fa0de417087850ff6215c2d58501128631da2d5d0731bf60de47af8055099e1b2c34194088a27133c085837912862414a118c26899f042c1bc89430746534c30b8611099e08342898b59168e2cb454481fd09fa41ca289c61107460de44a1851329a61844106894306f2042c1d184cf0c2e07dc71081ab20e613f463745139c422baa267cc811c422d4214bc617077d042e3658683021615643d286170c220c8a085d4d3097e1e940978611041a185c1bc91d310f60dfc08592a7052d12fe30b94dd1e222d221d8c6330c6e18445ac437987620de44a1881b0f4a185c3088e81077e048c629874d21ed0de625f894323a6048c1bc83b10e062b1a1d8c6110c2e1b2c08c868323a616aa1bcc6cb02321a0c8e9837909a2185c308851286f30de40bb8123097e250c8e985cb0076087c42d43799286474c2e584cf06f2048c25f81190076087c9cf89ec86f3048c25f86cb02321a0c4a191d306661e94b0681a70ac60de401d821f153e14041d844cf824612fc36581190d0645ac267960d0e162b4a267c123097e1b2c08c8683128645ac8e98a4f13f6133c10f86db00760de6a0e8e0f06f11c2e4a191d30e07087c01d85cba83a383c1bf43b18762442225fc6110c2e0464365868323a612fc2d5c4d10a27269420d9092897f18448e98123171e185c5bd894317222e2c4be81a70f4a047c50944a5a426012c5324467a3a6182c1679465094a484c6bb443b83ee2d120b4c63319a5026e04d84bf0006119c21d809b02d2518451044678136119c25fd3c724cd119e04d88df000610ec04d816909e618bc860824924be1a6c921923513361c0a04dc16923ae144c28d88e90e16119c2ac816909e618cc25f86330492295c0f79211023e026c17183a30b9512fea9f84be8a27144ca4981fd264d144e316846702d213cc69683a32a7e5c22233c1692c5a242c735862d24be39bc34d8513158d10ee385962d0a36536447443b98a9a311a0b4c16911920ee40018e6a8773232403487c124aa20ac40586970d724fa4b1693db087630cc3068e6082d3232403484f3273e241408c816924e628841dc85aa82d313cc48283a3273e04643668c0102d23f7ca4488db11921274a0f84f30a3631dc34c88e108cd23a6283869891b7236c4f348df80063f9a46dc8c900d213cc46d939f120a04641dc88df049207bc7b048df89be441246dc8c911b6000c8f248db919201a43668249249a46540f78e8691930e9c279939f120a04641d195830e160ee4a449266917312744738e3b0a8122d649b80d30dea0a9433748ad9c3a38a244fce1514a207fa44eca7720463eb40a98f54892f476424b89fe852f0efc4178296913357ac1a19483046a2ae2443c63b041921fe0938ba6897312e4195426589fa0992438d17f05bd219e2d6897890c7562421944678ab21a4c35a84668137026c26a4851a616169241bc87507c920b60fe82e309ca23a43c34819a2ca211c36782b703de1e74872828084d318c413448018a2e14440d347298246216a1bbc3771e4d04ae02b84db025654cc2e696648cef147c2ac849d0e5216fc33b8617064519de4e0849d0bfa147c48285590d2619dc87792f90b511ca640089c10232147c2ac800315ae206439491d31535206656b8aad05be1a841a0877f229e3efc2d1480180d215444fd880100062bc2400c559274e) (q (ReplayFast.packedGroup 6 0xe9a046c4e9011a022c20a843f08ae06340c78189036e27a410a8fa51e9e054c80c445789d21aac044808d0116115a21fc4e90d560224046808b087e115e7be8ff4887f46cc70884e9082a0234045818d031e06240dc915d1e9e40644f481531f491056355808d010e022c7be8ed0870f156c9d3838687ab23bc0c14387870e0f549c4811913810f56044808b11da3afc0fb88bc86ef0ddc1ea80070a3e10fc22b833308ce105447644678ab64e9a22bc37707aa115c21f846706621262233c089010e21bc23388f289331a3c2a6800118a1119e3a1937288af0ddc1ea80070a3e220c225c11f271110fe003851f070e10fc001897e887f022404582011d7d10562a680012ccd0f561bb839d873a27649ce88cf10250e7600189c686f34ac400343778112021c1bb837910c21e643cd87c50e8a0e74450854b26e60614000898b0232239c1ea86930aaa45ec48743d587460234225439d90c21e64404839d138e4e744ec439d86661a441ea4379873a10541bc88610f2e4674aad8868882b1a3c19983d5aafa51e21ced57d0d1e06041bc886f06623f4c4418387a03e46f4430437ba246186a1bcc54b0112021ca9c43778112021c4dd8377111e1544a9c437789d223e4044808b1d7e07dc462436992a601a44a041e38d7e0da41bb81e3074e0de21bbc3770a0e1afc1b486b92b0220ac3c084bb05bd0de6ac08f4110550dde35f83692afe2f6c319849886d30da41bb8b991aa620ac28c86c086ef18cc34e849906d218cc80b8ad486d318cc89c83690a0e05048d3436986d2137c256887e86d318cc1d395a109350d361a6856085630ac45894323a5260a22080c35d02010b8618e8ee0852f1b5c7fd86d71f1a2012021cf99204e374c791901b008624aa111d5190421071655989f9038e2b9a0d2cef71e45055e28b916282ab434c87483692051053e3428270822308b49f98e4c82170fcc6c140f58f9a0782055d26b0701028667286dc801b076ca9140078c161844050800724261294a328157001a069417091d30e46185c4c3880b0446206a050c157001a069417091d3000e1c8c90980a10c2e0714308898726361d44a3283d310165c147e540a18c22055c00681a505c2474c003872324261294a3280a102823e4c9c6933f0bed02860039213094a51940ab800d034a0b848e9872301423a9c30b81c51f26261c040908316da139c1ce40078c22069414b81a5001a474c00380ab0646474c0ab800d000e02ac30b8f83168608c4050866d01f902ae0a786172b81001e00681a5074e02840ab810b23a61a3c30b81552772495c088814d01ea4dc459e802b00320f540558461045e001a0aac617034a0554191cdfb279a02ba0aac10b0d8a055c00681a51d0202848e9868f08ce05542288fff07c9055674083a7035607f47c98df5028205542e141a586f6069424e9402834b0dec0d285d100e1071620a831481ff4e340e2874a81871024982400d81fe030c006419b893a0c8a07fc3330d1e00342ac8e1a801b00342ad91d30216055c1c383330c2e03fc97480a10d1e0de482b903106ee226c0cd8109279a04c443280fc801b042c8e9800d247626fc1c385a70db619b41be43d5825e206c1ea94a918150f5603a85051b41003630b83d5001a04bc057439d9ede3f440a99044870f26fc2d142e189f614040d3419f8d1e1aac1ce417b825e0296909819e814305ec05084db170a0292061c55909de030c24e90f482f74e7c0524103a952069a052c15723a6028408180a51f3a390c3ec87890e520b7a052c729025e27b454f8f05029a053c2d980190149040e08181568143055c05081038a0a1e4a050c0a1293e0284303815723a60e1c08182e11599040e8e98333014245842ab817b087e040a170ca9f05c21d8a1c3d6a902ad02860508297034b1a3c9cf810b23a61b1430b80fa814302848e980f51f86241430b882e81eb05349b88019070d0286199933102ae474c0a08a9b0142083407a80bd017602fc4ab87cf1532115c87140f5814237ec106813725c202bc9eb93cc8143055c8e9887101ea216cac388730216474c09b833306ea172c90980a1185e069409880ae81eb4ba4871833323a602f407a837d08af561c22b487182ae05048e98a9b0f9e2d8242dc141026e197ca51900722f2054c40547cfa3a6055c30587cf1539202e1068f051e7e050432f415782ae202c563885b15ae21c430a869890e3153409183a90a2253b242dc15710162b1ca438ada9017202c2ae815715b64e9c9ab8a832c062b5a405c80b0c2e1a62405c1570c222b5c3058ad922ea27ba0abc60b02ad1f06841907f07da422a252c4a50419055e30b81568b57447c1444007800e08342d58f3d08823cda2d5c74b1d4e087c78544e5823e048c50944cf8ba6221a0abc69904fa13948e98075099e16ac10f87c12de202045868723001a02f41188e9f02c2055c7bd47c18232474c3e0822f0056053405747c19c1205846e745ab823e2852267c69900ea09f4272810b23a616ac3e0880b09b60f9460d822f099e087c50a8b990a2e07146ee44cf8d321a3c26786c50255202e03a868f1b42145c3628b99043e36444c180ae8f831a64a6e96f10c8e02044c3931b0e46003405e8231113a1f0410f82351732145c79f47c19e923d2c1fc8f448b5716ac2a98b488b571a6403a827d09ca) (ReplayFast.packedGroup 6 0x173c760805b161603d2152c6390c261bf212fc613030a1acc01e8691009a4cd20c2c6130c721a2437e86b30d12093c31c825f04ba02fc0c287fd027d061630986b30006181458482a50baa0d640ff86910d1607bc01e8d0106ae043c88e82f126460c440c243598d663f943bc82f10de90a9631c824f000600f43098d010d161a2434886050d660d5c087825f04ba02fc02d804701960b4c6bb425f807a005c014941b27d509761ab86b301a625643b996ea849f0d642be92da8377000c01e8528827f181401e86390006184c3088b090a4a340409f8491116a15f437b83590376004c18e8fb903c248c4283413f807a184c00186110a4a02ec0239351263604fa0c2c63f1fca03d209fd3cd02960c941e84047817602f401e86130006184468085250c0a242402d822d049e559c0658185008e41847608b4b167e2cc424a813e830b340429283252d1d032e1d381ff15a22b74b6486b7019503561db8776807b184c0c28a310c7201c401e86110006016c2eb868705760c9453e403d80e251a430882a5030a0d6c01e9697110900f6302863914b60ef4703805b0b9a0e8c001803d115e45b431f80f503c2097c06a825d17da31ac0fb84ee84bb09748338be284bb0f4c27e8b3681ab2b7457386b72d9213f4896403d80b6559c0f083a3007a085c9fe80d504be3b0412e891a84bf559c5a58b550a920f748a0425d9d8235d441083f705723b6c85e825f20c5035612e8bc91662309415c96b50a92035201ec05b074613ec12e8bc9166238540fb831d007a1d9a27dc4fb16962b745f181f70572318227dc3d30c862a34573854922821edc88b435b8c22000c29642a58c22061403886390006184c33194690ada485437a82a50aaa12747e98541066e43bc1ad82bb03ce58320c2c6390d6201c43098a5b0d66004c35586830006559ca3485550a824ab49dc855f0dde452418e81e1030a00ec2b984fb0d6e0f4c10f8b8689f73ed44ce8b8709f61524a23407180e21844261c0031ba101c63a0863900e20edc26584c324c11d0631c80710aaa12744738b7f27de2e1239ac05b0e5f07bc18846fda6365bc42eb46f1a02e2b6235ec09b0d811a7610682488003000439a40f9800203e2096c00102590a7e000829e8277000409d46858002485a318c0010df9178e00094e68b9700046f145c380021cba2d9c00124090b0e00082c28ac311dc378829a8a6b50bc0fe81fe8a33000c30c44b3800631ac56e86132bb21a621eac60503c22b7463e84b307aa31ca259c5d90006184c25945078bb250740c244b398d61a6423e8c7d0c5e18ec25990b3054229645f182a7130912ce34c8c451a020ea428384b314b1141e8b0861889f72ea45d084fd170d13be15c83d320c5138e2f18994836f06dc0dc8e1089771b24528412b8d1e1cdc31d83eb0d562a8c2de86c9094a114409580ae894b1b245a486db07311176323845c89371244b518f468933106c2214467800e4f4222bc6c91c8d112e713931b29ba41bc11a90d284c70c641a88262887f1444ae344158a3e001a1eac62d2da90e7e31893028623026c7e042638d561bdc1888a4313f9096e12d825f04c634aa12dcd0504b6341a1cec9271086097c82f4387ab9604ba1bdca9d15ee2b6442c8ae286ef07f464c4369824a52fa0d2c57b0afa1ff20c4c4e305c506165d0840b15b9060e23493ce811b32740348c8481170c940978fb1034902268198bc880030234000938310561af434d8089011623040c18998811b00049c1882b0119060e0fe8ebe811b18149af8182810f04bc3498df6810b1e8493d40018002112c9c480850246220a042c001010e023422588a727120464430879500d2223c04286ab273e13cc2a4965a811b00041bb8089030a0da2043c087000206241bd808d11121e745ec437b8112022c9ad8741246e4e5a0c4c00106ee02240c2c37b10f1021e042800106ee0224043818910f22504430879b0e8a4dcc49e89c1023215440c241898112022c1a093970f2e1fe4042800110ba223c0018617112a182c1ea887c811b00041bb808901164e5c43c4085800222841bb894d073a26ec891935a800300043e3876a80030004046890f010a0ddc4a680870006271c44588d681d71474480408d8002269c00088610f2e1f5491b808d13161534ab5883b12de18cc30989c6811b00040428177235a3042042c557000205dc042890f235a26ec044808b0a924db431993a9138d0216000808901163afc0fb88d680030ddc1c380008017048c50e40098246069a000c00b000213a4044808b00124e5c1a087950f460dacb6780850572072c47c4085a3962312004c0890116002448a400b89d2238c044808b1d7e07dc45b4009ad7a2372000c4e90d1e1aac04695890002002470893551efa002c128843280170d6404280d30112022c4d48fef01d60be47bb40098002023427480890116002c4d481890a6a00247f792131b8646cc4d48653250a022c0448fed1fee1a3c30582ff126a3fa47f982390c2e0fd40ff4189800213a4046800b0de256243558557074214d4347808901161a340c482f11fdd062604580891ff20b6c41e8fe91d76060c49a85e11fe5002e3558f7c80031aac2748f7d011a000429c95890d561a3c043808b1c224d540db835b1d960bc41cf843280035624347818d031e062436e80010016))))) (q (q (q (ReplayFast.packedGroup 6 0x2d60f79658811f1a7c384408b843e44d45594043816a071200fd1610c26010c302861100b6078400186910116007c359835726462c2431f866307aa1a940478ae7184a323c1e985b10bce4acc122849304fe043c3238642811f1814308805b03c2010c045801f07aa1a9496d855f264618fc0c386130006549c0478bc9147e30dc0e385b10c5e526c8b1915f1006135c2f2408f8c22016c1ea847d0116010c00f93230cc21acc30986051612184402d81e100060f4c27e852d2259007e309861100b6061c001801f14f2324c6018c3b18fe13f477287eb2936329200fc0030c22016c309860503c2007c6358c2514c6323ca4d88031521007e00181870c22016c3099527011e0614080817d08fa071c00f836d026634020c2c1870c22016c30981e7030a308a0f3c05b0c22061c1a08be2830b000c30886130c0a016c0f084fd0ac61d3c8dc87eb0fda1edc8a083a3101a0612047c05b147e28bc52c847d09fa0d04166408b830e184402d86130006549c19c808f0202022c53c8a6314b211f427e82cc8117000c0c386110c26016ca938339011e04040be808b0902079c4d8885483cf000c30883390c0a07849f289dd0c82251a0becbed180620845f1847d0599022e00181870c22184c02d8339011e0404045836d0f4604cca4d8c8e82671e9c3f7818702fa3b9409984f32a4905f63d387ef09fa5a42080cbc9184a28fc61d8699038e0e5a047c08b0672061c308805b0c26010c00195270d6604040be808f235a2f246128c37038e1eb2047c10100861acc31e808b01aa05f45c286050c22016c0f091ad09660f4c36d81010c2618f404580d507ca010c12581e70122023a0f3c3bd03ce19aa047c08f1af1092e08085cd00861acc04582d7134505f61de863d0d224ea414b8ffb09824fd2080c6130c7a022c00186110b6e3cc4343852d099a134436d82c08117000c308805b030e022a021c611030e0c7402140b583c215cc10f8b77038e287a021c63d0006181430991490086184402d81e1030e02d4a969167063e01ec139866f035a281401d821f15661adc0aa40b58086016c30986110c0a000c01d8573016a040419a90d901950406309800300b618443028043007615cc05a8187038a47e435b9028816b00ec0f0821f016a2e1c23e88ac8087184c30285b7045e3cc42da8611030e0c74080864704ae000c02d91610086092c01d81e10c7a19bc13b905d1fa60a9410f8b8702fa3e02152c1ff13f2289c7c040438c8e00ec33693330e6238540e280428497198c446889e8203458431e80030c2616dc152824b0cda3cc42da86810c0a08bc02d8611030e0b8418e8433007620149978100849709fc125866e854b198c8f5410183c209cc080821f038909f67578f8700364884191424b968609520d4c2ad1db219620c3c61329a6458431e833110e60a84001818706320be41cc812f1e41061e308832082571cbc1244005a7ae00f2000c00118de00143a6800184fa00041ac8c4080032b640958c7b0c2e07f400082e5030e2f7c1ad82570d3201d4b2f823f2926092c40a412b800216fc1ad89a10352319c739851f1d2a15642d186170af204ac34c41a995b20d6c30b93d706a21a62000c00103c607841ad863b03520f6452a41a98c6600046338549030e2f7c5ce81c72c310006000806918f500065ce800118ce061c5ef83430352213442788550f021e3c3d482df2bca4e420d4c2a5030e2f7c1ad81a9261e1b3c62085510ad629520d4d0030dfe118c1a187a90f121c3c1b5836d05ba463407281a90b9500060c38bdf173a0d0c2a4918f1aa618cc8b292270e1e2134072800086b70d6c6378b47030e2f7c1cf8ad9057e185c03a8698873f0d6c6378b4703c218d4378435b800a061c5ef8b4715b20ae40018c672b461e9c3f786150e5a1a621acc1230dc62b620c3cad9030e0d6211fcd7b047d0d660028c6f04fb0d6418881e0800b00140f04187830e09f21acc1fd15b1061e0038523030e319a1a8d5d914a9061e00384f30b02148462083a7024653b4003852118821604279868f06a218ac47587eb030229540c3844118390d4600385211882048c1d391ba854b18cc0018c6e83774ec493e40058d7a20ac3c093930009061662f949b149904fe55382a517a206ec0c28bd30c2604fc5eb8aa7054a1cd45e842a583fa061466f8bd283772a9c0dd8bd700062f440c292cf17a506ee5538617177a01d40018bd1030a2f4c152863b179a58fc35283d303fa0d441ac91f907ca2c3443a81ba86b3112c252845686a308fc3aa87e70ebd0a960018bd1162a06145e988ab154d097e3ff87892ab506ee1d58dec830b18145e8860b17ae1af4415878105ba07f4553413f834e18445e88bbd12fa2f32088c6a902821e2c3ed94292b7213b207acb4b0ce62d9a049c5b1073d011e30881bb06ae000c359803d0c72184c6808605049e061407a809304ba011c9f993510aee02fc09f404780060d5c01e86131a0218140c280f50126093c3598b090d22097c02383511c72198408885cd002a230c18b4047849e06140018357007a184c680860501ea024c31c825d017e011a088c11108a235dc0ff425f8c72097405f87fd008d024e0138025283608b42bb856d012503d63098c4d04be184c323824f0d663df40018605007a340431c825d01e603c4337863f054a) (q (ReplayFast.packedGroup 6 0x2dec4888a1083571a841a491b68127082409e8bc50126302c2a682ea812704f40d58093165a0194859409384560d0404941ab827a28ec2a8822b03ae06ac127c9b1231d08ae044813d04121d4461a41ff811218440d580890c1607fc09e8583184108263058088827b07fc0448611035604f427041d78c22022209ec1ff01120bb4035c6cd2da9019636c86d70112075c10485bf00ca08ac50585bf00d62ccc61c86e903fd019603281ff0c5639ba032c5490a9a07fc1048beb04561b5c044813d049e147c032424f84562c9409f96c7181904f6594813d04d22f02125c0891842189c605423d8d9241b2115c089040f001c364820684131b6404486d72941081e36c95ee83af55940d540898112075c39a808883af14d40d541bb8682205a049d11b03fd02260dd8b31012606ac1008635108e37340dd8b31012606ac1008635108e0b743c087a30efe48dc0358c3b040e082404481d6841306ec59889710f7612742fe8431186e258c19c96f28127081c0dd8b3100060644302803d03c230dc06583a70125081e51f8207000630942a581bb166207fc0fb84f8840f28fc0dd8b3103561544a0641bb8c7608242ab83352752081c0d586330375082600f8a3f0aa201ac0d58c3b0c66463c85c8c0f13620a845e441bb8376211a103c7bb0a92111c61241bb83fa075a0b8c06900b6315c0b8813f1e9a001a0b8c1a703962b2c0b88b390376556a0b8c1a703962b2c02d8c5702e20cd4103806b0ad201d44008a22840f016c30b8c5682e3069c565805b18ae291caec817083cf184461f418980b6081c64781e700b628b463e8f3b0311081e0f38011000e13cc932820714c252fc52b4207875e104a008c01103cf016c62f8a4b034e16fc9328acf03fa0b8c3c387390f4a05c630b806a8023016c0658011191e2ffc53a81c707b61e8c3f5836d06721bdc2af83c12765004693285bf074e185c03583ad105a27dc57280111561016e034805b0d7a20ac1d38f40811f03a42d9405b80b6004e009801f008d016e35e882b011e01a41d3817100b6026c452405b80b601a406581a7027e026c21241cf84d629720b8d1fb14d1023e009808f003e05c2047c24f02e20cd4380805b00d218ec1ab80cb039e0f5c05f808f12b20ce415b83a70d7a20ac41a87a903ce026c1888dd703fa4e2a0f3c7f106d618bc5f941cf82e20cd4380863b06ae032c90c818501ae51e20c2c63b066a590c4ac417180d20e9c35e882b008e2102065c06901961acc009c05b002504e60728684822b31f451694be819705c406586ab0d6207843598b9515a2087c34a801f18be2cfc2d8955b0c261e148638138819705c435586b103c204543598695003e184c0c280cb043e073c34c8b4b03ee01d411f41cf892a087c0e78b3116ce0f4c2d8881f100617a20e7c495043e07dcaad8547096a1e143bf87650f161c1c11e91b50b620adc19c8a7509562ffa0c2caa117422ee400f85b1161e010c3bf955a82e31aac1d3817118ae1aac6398c8506d2061460b95fd108d06163558a6b0cf218ec8d6947882e305c43558ad115ba045435586b102fb07842d6806682e31aac35881e1026718ccb6a41158d563404359811503c6184c6b741158d560f043558d010c261aac98983a723264032082c68b022a0b6cb4540b5924e0e7493a8ed6813f4644360408f8dee11dc37a405b80b6023c05a809f05420414375861f0491041604d809f00b638e435f9243054201a41a7805b1c721afc05a80692a42023c02d8e390d7e490c35d88330fde027ca0f81a50abe163c23c89c50cdd027e05a805b00d209240f7809f053a1afc9218d6f2df102d619986b9206e0ccc99881a5011d027e02d876c811f23d435f805b00d2023c0b680d9020a0e9c12481ef27362eb450c84ff25522e3a047c08f00b623d435f8069013e19e434a809b016a0924a9081ef02664d7205ac55705d1027e04788f50d7e016c03486f70de60ce405a865111f6155c19c8945013e04642f840b58492548405a81ef02674e6c3178bac816b1b3c3ce832a811f04cc034805b11ea1afca0c808f2cc221ac082817102da26545d5817d0c7e3e8c23886fb016a10cc3768e6905b6268c5c783a72b4105f6099810502da1be404d833907121aea082c557020a14f2099c05b0d3902d66408b4f1d2e320a047c49d074e13aa02dc69100b6023c2e98180811f01c4099808f016a016a047c071026601a40c3808e826701a411540b583de5552047c3a70e2e1f8493240718aaa2604038408b803e00f2021c6a512d5007e00f81ef0622458400f8003030e1814308804300061844a938187003e07bc423808f011618bc647408f8c5e2ffa045c0030c22549c00f81ef108e022c0e396aa8117184400f81ef05ba1e1c3f7808f0baa000ca9386130f060ce496d855f0b2213cc4828d008087549c0f081ef1b6a0c7401d80430116214c5dc408f8006061c30887e3003e07bc302808f026610b405a81e12a4e0b743c287890f02202436787a3030a05f46198c8e830b18bc652417d986629d4afb8bfe811f59640f089e313b6023c4a741338fc618440c3801f0baa081c10481ef0c261814001863d195604cc406852502fa061433692a1168657042ff82551f9a483a0c2c85f258e11420becd010d32073c9458dc482670f9498583e7005a4fc2080c1ad0cdd) (ReplayFast.packedGroup 6 0x6c6133805f09120fac12081d700ba00941358661036a35a469d8d5d1ad6118c070829304de33d427381b104564c42137c6d30cfa0be49dc853c84d7017c12081d704d21224012868f0d26106498980a11a6608e468692231a3d09a620c8d5684cf103c02f425b8d2604ba120c05f03a6017c3478693238e352a110c05f0d1e1a4c8e341d780be1a3c34981d3238e33120e9c68f0d26131c24493e880bf017c0e986d30cfa075c67a876f0a79075e369868f0d261694294417d9aa235541fa8cbc826f009469c8067886a34da02fc1d3004a1b44337863f02fa07bc02f80670d1e1a4463986d30cfa31f44e7862480cf1a44349805b00ce59dc63a40678d26019c34b91591176310a033c6330d26016c62383b9117d017e01286d10cde1a440be88750412083412b92cd026e074c31f868f0d26017c6b28cc71a7a357c6948239076a08840eb85df0482019c56841d78d221a4c02d869b0d7620ac3fb8eb315a639d4578405f80be06c427381d6841311d497d41d7804a356c69a8cbf1a42075c22a828f047216ca0bec1d3004a1b44337863f0d221b543478693041205f40ce85f527fa1804140825b182e016c2fb88f709ce34d411d8cbe84b734542738d0e82fb04dc34786930442090412d817d15a1096e01286d10cde18fc09b822104821a4c02d88a90d7620c4403825b159a2b4c2d688f709ce179212dc69300b604dc11088a911660906348868f0d262bbc565923512d9088601286d10cde18fc348868f0d26192c30685f500ca08845778acb15e255844528ae1120e27ca110c68f0d2608845688af909ee0e9c2a7890713f1088633c867f0d26300418b833923fa2b4c39f8afa84130094368866f0d221a3c34982090c9618342fa8065033a2b5c56e8ac715b62b7c1d68fba84131a3c0e986910d26082456b8add158e016c45488ba8413009434786910c32017c0e986d10cde1b540ce93fd0c020a04102841d041232c46888d151a0e34146878d0d284e06c422a922d0f5e1ef2104c69108750816012892c83af0094a1380e9196d074e36984f30b4206d63478693098d06ae02d939b044254f48ef9420833b06740d58cb10472340a0d5c23b0bb906760128cb71a0e08dc68c40c1804a1a4436a86d103b603020bcc02504b633446668259199d04f60d9845f0456182206bc025196e0ff46994023997a32fc65880231965011609e8cbd008a32c2060c8d50419016602c86910d264cda044c3af15a1009633180250d221a3c30c80c101120094348867b0cf21a3c349866d01ae08340bc8603033a32c460b962b0a5633120cec691041a009434780f12a5a191c03e801d07c21c84b75876d182d05e6012866d0bf6537434880c1004a01943498cc3197e0fb48df40c18cda00940bc91730d221a3c34980d7041a03041df8721182e03743d54179804a019434886930cda05e41df859882f319b401280650d221a4c1fa81d281131a4412b820d011104f601c80371a19022601294dd04ae0224336813d004a1a4434786630c3219ec33c8ca71962305c0bc860305461db49424179998600948b992591982056621a8cbc827b009403286910d26030466b83fb2b5d030601286910d1e186434980c11a2204f42fd92591a4a355411b882e827b009403286910d260812060c02500ca1a3c34983f507f60ffc060852b1ab90306012868f0d2656da044c66d0112095c01286d30d221a3c34985a9074e340468982671baa305a044d44b004b02240608025002e1a4c0ce9183029604c466d8ca902b2336208bcd6f20190286348868f0d264c4c97881fd1ade31ca044c6d30daa1a4c04480a50112045c050813d1962051e67b814704d104f6044868f0d2209ac08b868f0142037419241178da61b5434991f1218902860da82088113045c0eb8693025e1a4433c867f0d1e0224050832506ea0c5c3b782411dee04f46578cbb195a05e41938cb5035632c406b874a84831b4c3478693195203c4a2d882724fe33a20ebc693025e1a3c04480a105fa075c77b8cdb19523364078945b02b633a20ebc2170d2604bc15b86bd10621d941208729027a32a2050c693025e1b4c36a868f0da2028465c8ef7027b4b0c12440898d1e0c840444117827a1a4c09786d30daa1a3c368811719b602840ac832105fa336208bc6910d1e1a4c08b413d80da1a4c097868f03ae04f429484c719fe057c67441d78cf219fc347844311a60c9209ec6d30d2604bc33685a908221694348868f037a4a54104802b00324d2c192813d08ee0b1c06e8ef7012504f6349812f0d2219ec33c868f0c06035c06e813c836b32e467c86d30daa1a4c36881d702be06d40508107070d082667c86d30daa1b4465c81d702be212c050414799ee1a3c19086d30daa1a4c0af820919ba06d40a3838684d7035c60b42698412057c4258cdc84ab1a3c1928cf92bba057c0eb884b2815092e348868f03c63502115c7b30b850826348869302be056466c84bf19d9075e0eb8cf083ff1a44347820d0b19022636986910daa1a3c34986d1025e02220f1c92303c6351a0ebd66f197106ae348826e827b078460b8ef71e71024e60b8cdc8113045c0504065811207fc032868f012640c40ff80890126001c34c851f0456160409e846105be1dfc3c3878b0fae06ac0eb83190412092c4888a3a83af07fc04486990a3e))) (q (ReplayFast.packedGroup 6 0xe601c803f19d6339a01fc421001d00e600784211aad00de01a8693001e1b4c34880650a3600dc6d180391aae01345c183c5005e00fa01cc6930a361a446b189cd034e0eb40e74037801e03cc2358490806b003c36985a5132e168a019c033006a003c34786930852131c6a540358cc200d40d68d44806b352403295a507da350a019c661001e1b4c0198429006a35142f98850806b003c019842900ca3524348869307da37846a140338da616a2011c3f900c9003e33c8023001e00cc33086f4806719fc007809f0046122402f805d0cf217fc0de83170201003e02f809f004612248d2848d08d2003c01286d30d2219e436a868f0d261b4433e81bf0536278459a88cd00b61504975802f063a23540ff4023801e1b4c33e8541004a027c01186d10cde017c04a84770afa194c069806901421a3c34980f72ce614a42154023812a0094368866f0c7e027c007805d0c1a017c36986910daa1a3c34981a900460ce415981bf11020d9489482e506ce49fc019828125ba208c49d868f0d2628f2019c0252e1e1b44337863f00be157c348820d01c2051c01a40238046017c01286d100ba19e433f86d50d1e15fc1be81bd062e0c74125402380be15d401286d506fa0952007c05f0a72017c0dc80250da200cc02c866f001e03dc0118039006e011402c86d1004a19bc31f805d01be017c12b855f0ede107c07081470885016604f803300be06e433c80588073027c019805f037219e401c805988d21234244866112ea1bd42ff4039a512017c01286d10cde03dc00740378d221a4c99c805d033a0e8c0198245013e183402f80250d261b4420c866f0c7e11dc01b805b2591008e019805d048a027c306805f004a1a4434986d100460e8c20c866f0c7e11dc964805b006e4ce40ce40378d221a3c57c90c915dd008e04f80a100ba33041f58cbd006e06740118cc90cc210d46614037a51210f46534033818218fc0198cc1006a198402c8159198500d602f855f004a1b543688cb105020382019c039006a024402f809f091a060c14592cb082e12240dc805d07d6009434886d50d1e1a4c368805911aa067401995e702f21dec5428a81151a142c69d403580721b5404f860d00be1b440608e5b0c7e157c0128059050200d40708d06806b017c0dc803300ee019a019c035006600dc666876919b901de14780250daa1b44140805d033a027ca13816d0c1a0fac02f855f0d221a3c34980770e26487407081ab0219019e02e819d013e0fac68e8d170522340c01b82590ef500e602e805f018218fc0dc8025007203d4a1380670162035c68f40b1813e0fac02f855f0d2208e4147892b0162095c38c820d0efa0b141b380e12009019e0128d3900ce34ca07ac05f0372027c0608091091a122449b85fe807300d401c803319ce1da466a40c180be06e4048809f0142017430683eb004a1a3c34986d10cde10642468183056a030402d925106a61884af8831d007207fc697803b04ae24aa060c09f004a1b4433784890bfe017a02ec693013e017424483a7091a017c23480250d2219e436a868f0da20304090805b270a08cc8a181e10036076c140929902f22cfc5ae84f5075e03d2090c0c100ba040604f848900be11a401286d50d1e1a4c14d837d020206d48e38d4e82031a4434781e28183027c02e8489091a017c01286790daa1b44080860d27fa030414091a5026e03340df86f5024104de12e85fe8243027c02e848900be11a4369867d045a00bc97589648203198402ec0a1013e017c2af80250d221b5434986d10cde1834966863f2d3e07cc9fe8281003600bc0e880e1196234446838d0f27ce3414684805d08a60a3417e82f719da342c0d7922d0f5e0f1c0228d0d0f7a0e1409d40e18d221a3c3498c1700b60382050c09f081e0282070ceb30bed037e04f83eb004a037c699892b1a3d037e04f83eb026e24ac06bcd23086a3492050c09f004a1024208860d0da219bc348868f0d260824300893510ea06740509313013e1b4c92740a19aae358c21a8d60813f035c04f806501420ff409040d7813e019405081d3004a1b4433780df19f9028604f80650d221a3c34995a5197a026c7e7409f813e331402f86930d1e038465f80652b4a32f41f680a11985027e02f809f01ae03849838d5681c3017c01286d11b46167408040d7813e017c012868f0d26038406b80a11a75035e04f80d701c30094368810081af1a4c348868f00ca3f3c02d805f013e038423986d30cfa45cc2ce8964813f019402f855f0d221a3c34983bf01ae04841fd83f11f9e356c2ce83a7013e0dca090c0650d221a4c1df80d700be1a3c0be80a18b3a149202fc6910d26075c05080650442017c1df80d782420ff41fb8d5080bf035c11080a103ae017c0e980e18d221a4c1df8d57254a3bf469340d78442028403280250d221a4c69d83bf01ad028602f868f0d26471c02f848903ae009434886790d1e1a4c13381b10dee06cc08b82050c1a106498980a1045603846998d311a6a34fc1d784d90dc2311a070c05d01c208e41208d211a3e3474148813c848300949fe80c1050e3434685813d1a1d08ae0128d3d1a2a08e469493fd01810816330805e8367017c3308d6904ce357422f81b11a9e06cc0128d3b0522075c07083eb00ba017c6b5860d053e09a42f080391a4e18c49fe80c10409) (q (ReplayFast.packedGroup 6 0x4c0568c870d2e05a492f412b8d7a20ac3c0819d1205016e64d86e916bd004e02d86bd10561e040c2801302564f5c0348902830b016c0c293d7025506160c286bd10560676a0c886c830b00f402d405f833a02b40d7805b15e20614565850b2cee07bc2c083a71be24dec06e862f00be2ab20d7c0ad033a0614095936527ae4cf20cec939030a14543098064830b04ac05681850e6a067455680ad0d7a20ac3ca8aed035e0cd454382472ce201a457841af815a156c35e882b0f2a1e0403481bb15e1067639a818501121db20c2c0ad0e6a2b82093c1270c560612056c283015a09240a1c335035d049e35e88350f5249eca89964a815b1f0c26f819d0f021af441480ad024e413c0df81430c5a2da416e94cf00bd050e093819d015a413c3f883a70d7a20a40df87810fee050c0c282df16d22d0425889168287067435e8829015a049c82781bf0fee122403283ab122e050a0dfd23316462c7c09f87f10d2e12a2093c127033a1e043fb85bf2832413c0df83a32072239a0dfc9172ab102b60ce87810b7e1ae46a980ad05bd06161a0818482871e042df82dd299e017c8618143095a049c5b24143a186050c3f8419d90561af20c2ceb11b0e15148ff41438a9a2d02060c611190102b603481190182016c35e88e710560e8c3fb87810f2a0b740a18b4f1906465c0b680ac8287080448b8b528183323c5aa9603008502ce1d48064815b1cec473408d8a46001a044c55b033901460f780dd008607f40444043811a29ac0218c57024a153c02891ba8087010c5fa82a116ba26dc535405184aa02340598a6a8087090463980510d660234535811f00862fd40348c85250e18a2028c08d00d20302021c0432bfa3c74056805114d502b6021825a80a32d745778c132ab61e143b8943080870a745d7819d19320144639860d03c216c42aa8c570196010c056877f272502b60cb8245037a124c40787970285014614e8baf033a31cc03280ad00a2065c1229269055606f40f481eb0926154c0df8c8503c213f42d8880f0fbe1e5c2af957b065102b62aa80ca80a3014432b861880a30a74167863b0662272490c8285030a4cbc03482a100a202b42928cfb0e790616167818506aa0872120c367209a092c046c17704820944133808c84a3096412e825117e9096612e825917e909761b3825c84d705dc120425584aa1604535811f0c56023416f87810f464b7c5fa87492bf90956366825518ad02ce08f82df0f0e1fbc3eb8745190a186c0b68c8518e602cc280893f01b109760bb824104b909a62f882df02da1dfc388853c84cf57f42a48c13108d09765fa825b9e3a060436b833304b605b46de81990eba04649da821d06722c9a12dcc171d7d09661a08c8518e6491c42a87a923950956a548c7284a32bbc1b38bb722362d740c1824b90ba29aa120d1ad035f18ec0d74085810a3ba211cc55711720652119c6c30d920334336860b021e3852115c5ef0bf2037a110cdf91bde1784706410b94a6042c6bc42098b9a037a102c7c1040a41f41f79080840b0fcc1fc907a83ff1144215806483c71b5c9f041df81ea54ca0bcc49f0b7205e20eecaa903ba182c00081df02662f7201fc3ab007d077e30881dd97c607740ef8bdc83bb078c0ee86b9000b00149e141e38c0a275435c813f2c66048c5df90dc83bf2f8435e882b0fee077c42b41dd944a0774032851b023e0e3caaa41df83fa2aa20eec4df0c262f72007c00f04a1076e0078ffe81f7003c07d40ed801e03b20ebc00f06110756007919880a3003c02840ad801e02b20e9c00f052907460078bca839f003c4d741c9801e16f2087c00f021d06060078180837f003c35141bd801e4df20dac00f0c4506ce00785ec8363003c62841af801e51e20d5c00f124906a6007832e833b003c1744015801e00520c1c00f0e6d05f600795c882f7003c1854179801e0c020b3c00f1bbd056600782fe828f003c4c1413d801e599209bc00f2b99048600785ba822f003c6e34101801e4be207ac00f072903ae007917a81c3003c0ef40df801e1a3206bc00f0db903065d78c8518e6059c53540b18a024802052ca5100c902861f2816f25c5027e28b8064812b0d0440c4093877603aa03bc3ab0065019e1d6806480bf20d43d4882b0f2a5b3c93d81d52ce1017603a82be80b30eb41df8f64808b047c0fe95db0f4900fe30b806480730e3c946403791d61faa01ac3af22ae0d7a019d4d900c9009607481c90b2d003e007802501e6109c040800e804b00cc01286d10cdd00ce00786910daa1b44019804b041a4d2c0ee8752806700e40078429006e00fc08c803500661a3c3498ef7098e003c3479213227e0c9201fc035001e009434886d50d1e1b446898c1724260a2201bc00f0da61b54349817b0da2009436a8037051200d4348868f012500e601a800f004a1b4c34886d50d1e1a4c368931b0c8e10e41448ef704b6024a01ac69300b618fc01a855f007e3acc01c9624807f00fc00786d30daa1a4c98d8439049100fe01f803904b633a401a855f0d26016c31f800f0da63acc21385a91ed500fe214800e806b00d401cc693001e1b4c36a80a4806f484c0074035801e00dc21380350d1e1a4c294825b006e00d43498039007e01146b189cd0011011634984af0b12069a01fc25b0d26016c348868f19d225dc08b94a71ed5) (ReplayFast.packedGroup 6 0x32c0cb8647097607fa0cbc197007a09fc1648663125d032e01e86ab0c22005c0de81e90556128c24e819f0036032c8d983c70cc2185c032807f01bb12ec7f240cb807a1aac0de80691efa0aac1268379125e15849db8a050c76128c431853f0db6155c331827c8147385405a8a83150a2a244be8a86807b005c03480a30c72184c8a480a3003e184c0328069002e00f406583a9074e10fa065c0cb03c2026c133821f16120b6c2928d012161028e009863301460bac0d281fd00a201a406e81152c320cec5b181c48147004c319801703c2016eaa682dc802f192c00b8605014618ec30581a50cde2654034860d2d4603bc00984690d62016c8a881ef04fe06f49348760834b01a41d393d7053d028e30680a2818b2d0c2e040a38c16024617582b500ca1ec400940178c1a0adc271899500ca005c30281a50af6231c30582b500260bac3c8833900d2016c1d588110ffe1ea42d792d706d6152414740298756019200bc0c500d202dc248802907c2181404880a3002e182c39585250e79064e1538c108117007c045418f8512061e23e8064824f07f408a40c78942073a02cc63b27f10146439818700a20a841df80c700b2022431d833100ca0b3c093866f031e065c142861919f637ec2f98d8b055a27920c7c2cf0c7619bc31f8187002609148648010824f0164a0b8487091e049a02cc2a100a201940c38013066214bc680856904d60ab40978da100ea016404d405180a20042093d4d301d30d341904051a9a601449b48485091a0c84a0b834d10e501463068331059e061c1b3863b04ae18fc093887305660e3461885952d4e1964289844f08ea0c8417282f9243636dc13e93d701ae064c0c782b103b203a4028828d0586369c41c8dc080a3004c3fa80512191049ea0b8485091a3dc4439407184ca019202fce5f1aa62132019c1fd04b50046038801300be00440198281024e18cc11c8283054e18ec1a08b630a9206c4139423980660a0400881270aa2093a02fc033050208e4141824b00be09cc0e382a3289e09a202fc55100660a040018013231e1dd414c805e84d31e8c93e805e847309dc00282b5049609dc002801300660a04008812706121524139826f0d420d0424e855d040209a491c811902da510411c427784ee0a8c00f808b04ef00440198277058a1b3c14082831362049a13bc301049609dc184c01100660a043f887a3024e40cc02f42778a9a09da180c18304ee399c1394043a81a004e009804284d7004c13541c5802607120a4c01302910bfe009871a85ef004c50d410d80260432176c013080d078600981e085d7004c60b42e980262572170c0132d910b6e00990c6858f004c95e42c580264ad2063c013018d0b0600993d8856b004cafe42ad80263bda153c01323590a9600996b28547004cab3429f8026549a14bc01312190a5600989e28523004c4ef428f80262fb2145c01313f10a260098a62850f004c5064283802629d2140c01317fd09de0098c5e84e7004c647426f802631f2133c013172909760098ae684b7004c57e425980262cfa12ac01316a909460098b208497004c5b3424980262daa123c013180509060098c7e83d7004c64941bf80262eea0ddc01318c506be0098a2e833b004c53c418580262d2a0b4c01315b904ae0098a8c824f004c652411580262aca06ec013154102b60098a588137004c568403580262932019c013006a026c95a8a7518be00cc0c3871526cd026e009826b006500d6150803380262d9c03895fd00860804019809b006a22c416e87850ee229d423f8e132892094ca0282b7023e4bccb6f403580262d9c03895fd0086080401982dd0f0e1f5c3c287fb18be28b401a409b80264adc42340338026026c00980ad06662d9c03880430402156c16e92390f0a05b43fd8199023200cc57c40ad80262d9c0388043040257f419c82dd0f0a1fec3b88af9015a087415b826d012e44fc08c803380261b8c465803318bd02b6009809b96ce01c402182012bfa4164647407180e200443f14071802629d408f82df0f0e1fbc0088ca50006323c9d08c7c80bf004c57c40118026016c0088bff00e2004c04d405b8026017c0098af906ee010c0088bff00b616040c4808b05ba1e143bf87fb246e4cec0f093870d6226543c88339065605b42aa849d0a82003cad8408b80261c52008c0130022022c0018c8e8117004c02d808b022a317a045c08b0023004c008805f80d2323a008c0110026016c53a81c70a962ee438a96188023004c02d8a7500860d9c2c08011038e017c19c87151fa9017e02d92db0abe0a9c009805b14ea152c38a916280b7004c02d805f27ae317a02dc01300b6026e62f805f802601a46478549295231f202dc0132ace2d9c0348c8f0a92001491280428073004c02395fc80271cd4009805b0072026c0568c750d361aec4158a6d2936326a01cc03900b702b402f801301ba060c02d833302d2156c35e8829229e20ac3ca87810d7204ac8f181270abe12242d185650a5505a664d8b5f0dd22fda02dc0dd03061af441587950f02156c009805f015a1db4095805b037604ae05691d081bb05a4397812b0026037435e8549105602b40c291fb17e5061635e882b0fe21d5c35e882b0f2a1e0419a8557037505a63978013015a321c92a882b10521e548a780dd02d22f9c2b283a682d3)))) (q (q (ReplayFast.packedGroup 6 0x50b42b887fc8197156c2d283330201014e08c8559082a0144127913f00a61694af383cc80a7105408c824f227e53642ac83330332034c001853709a64c1c02980eb00a20c8428c934120221ad406582d302f2087212fc0751bd1094e8378de9033e41c2075c559227e0ccc32381990ede110a069c55909aa16a42d1807b1b3202ba065c64d0c9e04642ac824f227e0ccca16819901d6169429b81b909a6034c4b18053019605cc17881aa81d750b40078665091e08741a680ea849f047c20a8051050e000c126c0130497580c00841539f6e054c8154245807e1112075c0eb248a087211cc1fd0025089608a800f04b6060c0c9803f049d08160b6854083f3224412a41e98256224414541d98ac605048f441d782da1dfc38880d883ab158c09693b280cb100403241cf880a01920e2c3cb00c906f61e78064836f0fb403241b187e601920d2c3f100c9067e1fa8064832f0fdc032419187f601920c6c3fd00c901d603a806483131444032417d87de01920bac3ff00c905c6282806482af0f4c032412d89fa0192085c5d5165d03ee1bc805081e7006c112405d80ba5072077c54b1f5103ae04482ca8197003c32e40c38722030a002c6110009031e0b88c58818b003c3f140b7876604b2051c00f0afd017615781d680b7003c0c840478a92097201fc55105160b0414f8193050e000c00981f9007e1b3430687b100c901163669636807f0a7c001829f058253640f08013007e01143208010808b01940f0803f0d3e154447782ed136500fe14f80690aa2067201cc287038e094200bc0011506219c56b400f802e00e400786112831005e0078617008a4f5c30883bf066a005c0348569007e2a8c29381fe807f01149eb800f274e0cd430b861100d219b424d80ef03c601646fd93cd0a1d00e6007861700ca184401f8045002e01a401c8047034e4f5c9c689030f0a1fec02d8b4f15c20ae403a839a80b727445a8805d15c5011e007803f0c2e53040324039801e0114274803f00d2129c1d3800f0d56184428680ea801f003c01c804500d2007c9eb8013008e06340d34047803e004c00b892103c100fe01f805b002e07840228047003e4f5c0098921027d011e007803f00b6005c0f08251008e004c2d686350fc9016e0228307001d00fe02281430c22003c32d803f01460ce432a80b70caa016a05bcb1b13862fca051c00f0cb600fc30893230c7e028c58d8aad0f922fca051c00f0c22196c32a803f00b7456c02d403f8c22005c32a8bf1163a18d401f9620808b003c0228017008e02dc051865b0c31028e05180c503aa011419b40c5816e019402280470d66005c03486f32832031c06280fb140e211a062c069002e1acc0228047016e1bcc9918e39018e50642af8339018a0194865922717ce432c0ab40c580d2005c3598045008e1bcc9918e39018e506419c80c522a1031e1d380c701e503169c686551faa1d2a05bc617008a00e6023801305d6005c0f0803900b5028e02280470a8a028c30b80110196004a051c6d7008a011c1ab86b3002e01a40328b090216083430c86c91efa05d49918e390de6155499785310e1a0efc087817d016e062433680c50145062633780f1097505f603482d52d0d05d602286b30216005c02386190d923df41068b0900ca01a433086630a4e098c26284bb0e0a02d424b8ea482171acc00b8b09008a011c03481890cc20194106817d08361c14040807f130e081405d80190e9605d4085417d841a05f460c41898a8a011402386b300d238e4379855f0aaa0194740819f032e06220cfc12f21963b4c79641978c5a35b409f95bd034d05f607f8b92808b0114060c6b3001d0116007801f002e01a402280c103c2004c316829f02fa094c6ac82c7075e06362c1809a82fb0e8c6ac40c1808a185c0328069002e007c14e8b090182145c0c6810502fa0f4c0ee81970c5a5264799854b13dd065e85595d915ad05f628b817d21565764575417d8c5a52644fa8aaf0a963cca060c0c1031a05f4632949915a9063686594992aa1030657194990181011614e801f002e01a4008861700ca03ec58493fb008a3224634817d8a0a0f4c08240458022145c022810507a62b6caec8a56808b2bcc0228a6e820b40a4364903e81f72bb464195d914d103de8ad8ab1163e2fe412f933a81e7155424e83712ae103ae9c6884681970bac8a840a99356126201ec12f0e523d62007c03d0c2e00f43558467007a1aac065932f015203cc8d994ad001e1ff49e5400f81d6005c01e86c9019603cc8d994ad01521aac0078aa300ca4cbc3088069093a15542a0817d11ca281424d88b512f6294436c80fb26825b6a079c0a9007a003c355932f0c22005c32980eb093a1554a0f854101a605f4330866303aa10dc0c6841b01ed02a601e800f0196184403480bb13ae06dc2be95c1077e14fc2ab86c901523b82007c6ab001e218a075c0690a4d03760708222819700f4355801701ba03ac06581db266503ae30b803c8197037403481050c76032c01e86ab265e1844032849b077e4c345a180f301de3f34075892f0a4e3f9206ec105007a1aac00b819f0c2e065c06e4105807a1aac308801727ae12742aa89d702fa0e8429e81051345065e0ed936e81bb00f430883bf00ca067c0cb931b01b9067e31d803d26d219bc164892e832f00f430883bf00ca) (q (ReplayFast.packedGroup 6 0xf0c4d2814d0d5e034c17a86ca8023184400140058006156428f86110335000e001801f0025000e008802504a200d40ee80130c6e003c1238003000a0a3c01f80390109009600980030066003c01c8041004a09040f5819d025a061c4c24041806600e4009803f001e01040238637030a0954021812d0fda18143db81e102ae073c03a8126808f00fc01a849d0aaa20743f887c50fd6010c023805b05120e8c04c88e70892046421682052759011e01f86cf0e8e00d4038809b029202b41d1925301dd010601c80eb0c6e00cc01c803f006a1fc43f5804111ce0e8c0218033007e1b3c3d4881d0ee200e407a809d26560ae493e826d02fe063a021c185050e075412a4041806600fc3678789002618e401a811905c607bc06a8b85006900e63098012806700d40028012804b003c31b82488027004c3198035093a00e400980110066010c01f86cf0f120094a208119044a08e41714025808602dc01280412c2a0a22020c043007e0102021c03527ae00ca020c025016e003c0e5804701620102019c035004a00e405b94d9049a1ccc12a8043010656f2012c00f004a004c319803f006500960078035007200940f5851d016e004c3198241052a1274a92809323760b7c3bf878b27a606fc09081e100d6096a012c0b7001e004c3198241052215246a986cf0f461fac3c48065067e0cf403b836f0a024ddc012847b299e50342d94077839602da032c0130c661524023d5fb016d00e601c80908087152412a4039801e004401c80b70026011c021834105d2160c0f54047806a127401c82bb0746011c31d8335002618cc05b800f002639bc04a825a808f004c366808f008d01463198050807301940078039002200d417480db27ae00fa032c0110072003c17f80b700260ba403a82be80bf45cc9564039801e00e401a804302ee02dc0c982492236096a01cc035008605dc05b80390326061488d8168807300d402180b700ee05c43508039002600a40c180b9040207f414b805f02da49dc77481c10f3a1e5442a80650bc61b9202fc6a101b2017c2af884d109e21543c087dd0f520b7caf284f0817302e491c4043807e003c05b8013018a06743198042818b00fc05b80132c2a031431d82a70c66206206dc4e1002502e6422816d109e017a032c1710f6a019205bc035016e53640088115002600a4319808e816f00440ee800f048e0a3c2b18549002618cc350918f245e1e2416e81fd05d101061a08240807300e41358040811f08e4b104085830e01c2020c0130496010202fc6a11cee1b9a020c011001e004c01a82ff04a2061412486a100be0954020851d2a4a0b7c0eb85f0808301dc3508063037a071402086e70dca157c2b3829301b205b493692770be207d410180e5037101de99085030109010642688550f021e543d482dd05be0ca419596cf03ea010408d828d034604e201cc011007e004c01c81af0c66264201cc039001e18ec01f801300ee06741538633012901de01f800f0026585431980338066211a021c6cf0f3a1fcc8ce84b9244d00e606282b50022004c095804304a20d141a38011007e1b3c3d487f3233a0a1c1288063023a06ec0fa8039017207f401f806300ee1134122845901b501de0318453011d00e6008803f006a01dc0418255007202dc2c941bb807e211a095c00f033a09240958011048e1d6c15c825a8257003c1248201002503160628043807e010a062c2b5002209442b78286813700fc03881490899016e0fc8288804338ac87b81a521fd0046010803505420bac008949300250086302802080a300a46ac402180a2026c309805b018a04640078003004200fc095824904aa020c0c383e90b1d04ae01f81270c6e00fc5ea41278256096c0b4825d05c218dc03840c5806a130c04d409d83ee03aa04dc03505420ad417580130c3207842d685c50ffe1e2401a8555093a3aac2ed408381060952045c0cd2385020e2b18184806b00d4045805101060e9c093809c8107000c00980350022014417580531efd00d6062800f0116049c0dd808304b2026c01f80348107003c09381bb018a0a94041412781160862062c13f0a9a031404586cf0f12000c09340c581160e9c3678789018a049e009812705b9031604583a70d9e1e2408a955b003e094204dc00f03760d040458b6303060e9a041d11b013500d604180348117022c31b82b5018a0bdc001825504b252fc0c2409d813a211a0dcc11b0d0906ae10680a90ede359c3a582528333001c364898708360f7c788939882f3288c6ed81b11bb105ce0b98e25033e43c20b9c1b70322389a09bc0891eb1043687381a521d103eea9984cc81eb0b840f440ed82ea389a075c18704a903a63d495a281a703d441240cbabda1dfa055cc9b16b62fcc2018aec814f15340c488a2811b38bc87d81a5220501162d6804510cd02266ca81a51eb5014e0448053011a03ec044805300060ab400382d1041a3b4c15683bf005208f2046c08d0559027612c81f7013502262ad833302020ccc08c913f0196034c1c0821d285a022404e8881235615c4074408981d60224001820d0666046489f80890ab6066406580d30702087405380bf00065064076800f02da50b429b9203063202ac17d82f100260bac08681ab0bd6078409b96a702be0882075c1190ab60ccc0b9819881a7156c19981990372) (ReplayFast.packedGroup 6 0x1c07b41b38466000a0d7c00717c906ae003867080df001c03741118222000a0d1c0070705067630a80028337288c0014199800e1c7a0c9c6770005063e0038a5a830b001c41f41818c4e000a0bfc913000505b6236800282d7001c30e41699f66000a0b2d3a7000505860038b7282b7001c95c4153800e19520a4c0072aa105168b58002827f001cb75413d800e485209cc0072d1904d6003963e825b001c976412b800e4752094c5230005049e362800282431b0c001411f8d5e000a08ec6ad0005046e2908002822b001c5f94113800e2ab2085c007027d041e0038a2881ff001c1b040fb800e2f9a07ac00706c503ce0038ab081df001c5f840eb800e2aaa072c6c900050386365800281b7001c58d40d5800e2de2069c00717ed03160038bfc8187147c00140b98006185c001838b0172030c7b381970836367a061c0b9003e47e205cc00300b20e2c3648f63031a05f46cf8f67028a3d2405c8f530c22182c042882f046a3cf4025887500060e2c7b1818d1b3e01f405f817d07c23d9a05cc0031ec60e2c0c694dd1b3d02de00186110c662e3a058c017148d02b600b89ec8147001c0ee40a1800e0d7204ec555093a03ec9cf409b8aa61682041c003000e0b6401586af045a0c4cb44966880e7003c0144059a056009402c8e2902ca057c46c91071eba01e408380a5252a1dbc42580cf01b2415c1f04059a0560164883815b02c23edc89e8f5c80b310a44c3807f01023d7400c80bb0296054a002c059004a001c014807b000a24cc04180728123000c27986c9020a288c0d2902680e701cc001405fa60e017a02cc003005201649cf88e70a4248249eb80110bee0834364825e80b3000c2aa93a7000e000c08c849d0aaa024428f83a50792122c06183a300b2026c710861117ed0166001851f093a0f241d1802900b2183c30a8b6512962d7a02cc00700062d342aa849d265a00a40b880751c56391c57f815700b22d946fa86070bed026e01482b9005207dc04cc2e30f0a1d941218095804a01d2048c1290232024401280030052023c041807f00ea072c3088007000600a459181f7041a37d43648de88123000c01480910c2a17dc00390c3013202545f78549265502665ab91ba812b52ac93e4091810601d4392816a8053000c30b801115e2001c55a863301222b4c56f81710052023c0e58549030e3722014c0030a3e2b7c014860b15ee02140ab91210216420ca708093a7ae0012048c6330431023e0018611190e00a457480030c22321c13d860b191902260c48e34810b1554050408382e2027c636407bade2261c473407380ea288a029c0070635005e003813f002e003c56987291fb1005e003813f0386000c03d81a70c2e18440348053010601cc00b96248107001c09f80c71da64f2203dc00700a604fc2c081c7004a04b409785271e5a003c363962480e707f40b8807523620b8a029c55100a6079c001405d8606000a029cac703fa047c319932a802f001c09f96cf04361e8a003c003000e1b2400b403fa9522b5200bc003007e001c00b80531e99005e001803f00e604bc00f8007004a01ac00b8d951eba01740b7840d1eb206447ae406bade2265c040807f1eb23d7405f801d036e0f8c7ad403da0da0e8c6f4807b0322103483840178006003c039803f0c22534c413820d0cda0dfc00b8e150f7e089a00bc0030cda0dfc19c882700d6534c305861108f201cc01f8f83002e014c09780890079005e0018073000e13cc01f83a7002e020c16681a7271a12d44f84083801e01cc4fd8003000e13cc01f85f7096a2b4a03dd06f20da06946f4407787c60292039c333070219a40c04071877e43e47168075105d01ae001803f0e0501766ca819f1eb500fe00180070d9200fa02cd35101c2084a01fc07100d600fc4428003007e001c03884c506624bbc13c8380807f00fc00180710662184431d82cf01e6016201fc01f000601c4003807300f611e425e806b082a13cc0078611041a19b41bf833900ba085470a80b526f200fa039c0030c1601c40b780070a425bc4264806b0c2206aa038c003000e14840cc88e7001e000c00385210c1601ac26d83e518361b24052807124ae08bc00180070d9200ec305806b082a13cc308866d0cc2534c106837f1c2a0ce4b0b837b1f7a03fc2f0810480e3000c00386c90a42182c03584db07ca029420a86670cda224c051813501b101ae001855d06664bbc103800280cb0f94052405b824623ac0394055827a59b2027d1f91f06439c0c890ea8093388c8768197031a43a48fc90e6808f536c052404380ea389a020ce2320d608ec868403f95062a3c1668a8480731c0c00140358006182c1f3401f8c16000a009c4cd09a2500c009801f00221cc436d86d70cda16aa00fc00309a2500c00f861700061b2c35689870071007e001803509a21b1400f8166806b000c01284cd0db61b5c2689403002600d434086ad1d5200e48b4845c807307fc26d83e4806b0094268898703fe00d40d981b4806b134400994030d12021a012c6170005004e00186170006212400e801309a20124012860b07c9004e001860b109201340094033a25e44dc0cb8e52802747e42ae8013099602ba012c05700aa013c0ff866d03c5004e24e80050022004c00c884902961b5c36d95c101e607fa009c01303fe570408940138006))) (q (ReplayFast.packedGroup 6 0x102a020c6a9092a050472188eb0fa21e3408882ef043e0312017c021001a009c08d83a7005e00d60e58021001a009c08d83a709e600d4060819d0a1a596c10d80c6806b0084006802702360e9c01a80012952317201ac6a7043e0cec738402f801a046c020802f09e600d2020c00f172d00d60e588ff0192016c3ec823b01d100be5d18b8b01821432005c563014600042ab800b00522e2c733863702ca2c12014c21f0686010401d400b81462a5c0058ac6804f0074013802f001e02840c28029004500be008800f001a0efc26480a1030a3c52013c021003a0044013800d005e083443a863b0342012c01a804d814a4dbc3374035801e00845a195c12666198407a80348097003400881a10cda0192017c011001a02a4010801d0022009c70a866d001a048405281db07c9009e118822f01a22d0c017903b00ed0076018804b0022003c006899700b2484c904918100360074117802528b602f405d80bf24060f5c1f180270cbe41bc0db906c80970044909804b041a4b0c19a8e5680630034018811b00f6007c00680310042046c00884431836136c2648823045e0f940528091007a00ec0a481a3046e1c72013c03b001a009c1738a01088205a2018c025004200c2020d41d1c1e36d40204049a84a3192018c5270019008600f80208053013c71140218052003406180210062139440d8129009200ec10f87288093191c8a1921f0f9602d413f8716806300340618021025e04a40358029801a030c0108226804f439c0db90e8804300340948021132e191c9048987120e065429c8ee080470434711402180420034061812900d2009c2ce8023005205ac03a8443291a36c482b84e725fa389a014c069014200340948e2321ce069487492fd0242076a011c0230885009e0108027003e01a4050800d025247e40148e2700de388a014c00d025201d2013c00d025201640b9812103b64c144834023801a04a47e34021804201a40d7402180d20282006c025009a0034010859b1692037c4df842e8043003400f8f830022209c243848f0042038c2d1400d803e004402c8025015e01340068027004600c406f8029028a197c0a98343249220bc1df90e721ee29140d883e721e100c6012804d00b2009400680af004e008c06f80290022197c0a980491131009e963941b23ee4d4402580270061008e83981b1004641bc8fc906c8093157c04d400d81be0094006403580760c3c0318160801b007c006882700b200d407680f12a5a06c4011806c806b0044024803500990126963804b004e084201ac64703c62d22006c01f001a051405780591f060084008866d0c761984070804d1eea1a0c24380e3077e40ec11180a11c2a0122006c03501be04141548011004a007c31d800d0762191c0f989692ade008201ac0df006a1d62010c0ab004100a6012807d0052038408e80ec80fb00a403e866d00b101f600f8029004606c405780f12a5a01b603e8e9321e100a60148035823a0382014c011028a00d40148c972932328201ac145005201b405c80d1017a05140148011004a00d4070811f045e36d481d801b00fa02ac6bf40b9817208c406fc11f01c102e60a2802900db00ec10f80b900da05140148011004a209c070804d023e2e8c5d880d502ae0afc588863b0cde06b42d3812d02a902e605c80250cc202bc02c40b9828a00a470a80630022009441b4063807609d413885e128cd0136031804d104e016406f81b10046038408f814521e200d452280b881bf106c031c04d028a004400f80e1015e1a0c02c8f83015600e4ae0903b134a155442485ff123a14ea026c01f028a004401280e1023e03b486a80df0cc206b4665805921fe114c0578063036e43dc8b3804d004e480c108902d21da59ec07c40ed804a19b402c80af01e254b403e90f7003a06dc58340df804a03b405780591f06008433380e1023e037c0a29149168600e4ae08cef0aaa1e7c07a8585153903b60128011104e0164337863b099e41cc0c3938c81bf44746da8d7e815f037c057816f01da43fa06fc0df004605d471240dfa1ee064471540b9836243c423a847321f23b7c2c3808e815f06c40cf8e2a815702ac713818d21e102ae0be81971c49025e055809702ea06c471840ab9c66444c0cb9118812f38d40cf9114804f006c03f8026805700ac88a9119036e4442015c02b222605f4887402b804606c48864027812e02ac0078139023e038400d802b0262009c17e80ae804f006c017802711fa047c05d802b1ddd02ae01780110139025e05d802b02a2014c2174003815605d40cf8002806700cc043c0871c9206c472a408782ea067c8994049830a012202bc2f30455015600f8025017206fc02a8987037207fa02ac0b900b20094093801100aa1a240ef4055804a016409381bb037e02e402a80850022003c2aa8faf02ce014c02b83a301be021c16b81e505ea23440b281a9012e04fc4b292ac812f009405c8987037603f416f87850efe1fec8a7815b1d3651dc04b8e9115c1056e0148a83150a056c92341bf81ca01620ddc05901ca009405c801f00b249240df40fd89ba03f4321843b037506fe093898700aa07fc09790570ab65b742d04055a30a173402a41678baa059a0ddc1971be506e6042905707c905e6059810a820b007c7074003820a000a055c1790005001e00380aa81ef) (q (ReplayFast.packedGroup 6 0x1ec24e8555023e00349cf84cd0232059c02f80550006039c004812b252e025c1a0834b014603ac03a817102ba36ec72381f103f607140de813a8013155424e800d109213349cf80d9255a42bc0c5839300120272000c00d0b021554000849d273e2124a9b866701b2035c0c590ae8003001400080cf0aaa1c2c08f8581093a4e7c266811902ce212c02f80550006162c019846f0a820054299800927ae06ac0ae40018aaa1c2c08f8581093a4cb49cf84cd1092046402f80550006162c043829b0116259494b839311fa0c5c0008018802b04240c58b6e8027156406185a8800f001401280070c8200342ec80150036008c008820d00262bb45458a07008a37ac0b190788027083403a8de50025006e32080290022190400a85d900260d0407b401380ea08340068b5b002607dc2aa870b18e205c46fa40158c82008400a80f310ba050c4fb401580220084003801b0c8200343228075003a38d400a8bb31fb637ac0fe80270229008600d8641005201d40108217002201d43208341047e07f408a4029868203ca00dc07f0102484c98d94dd003602f4ae14021801a190401485e102ae382404f80208053001c00685d90c7e00a422d930b1c8d00a6320809f02e20086010809318d100860c483410215007603a800d0bb20084011801d1c6a3a040c180171495008e00696f1104e2c3401540218bb21554042870b1c6217846ff401380ea003462a8b5b0312048c0fb8f3f130e37d2005c0b30312571a003c6df02721904005800d0bb2004401280810026001c01080f680270094008864100460034322869f0c7e18ec014811500ea16b40fe823f05ba108c2f087850efe0adc3fd87b90e0e19bc2e3849308f20e8c0098135039d00a619c802784ae004442e8075004e07f4534802927920464091864918a900a600881cb0306320a013c7272cbe5b4411f82bd03820182011c02500222bb44908051159e15240c98ae48043083450381cd2da1007603a80888003015c000401982b2000200ac2fd00010036072800080170be400040098ba2035a002c0530003003c004800d000204a40c08011003e001400a800b004e04dc052812f2b7612fc2ce86670cc2167c08b8183007a02340c585f700e21b8429e8023065a0072005c001001a04a40088009030200541df800a802b00040068129003e0f9c1f2943d003205ec00a400b801a0004004800b0252007c002801103020244417815f1c49002e0048001001a04a400f8005023e002c3b7802700420c140da80a50b3a167c0e8853e80430084013800900020034094801f000a00440c08e15099e21d410683e5009a060c33080631035009e0008009001a04a40c080388043002c0008009001a04a400f8005002206043368669004e04f40c780210295009e00480010cda002c0068129003e00140088181023e060c164881b004e0c1411681b5008d009e000866d00b2198c0068129003e0014013817307ce50f400a4027801200ec000800d0252007c0028011030205bc9d2814e80170464005401980020034094801f00320f9a005c001001a04a400f800a802b002408f80cf03320052000c01f0001005600a830c803b074c0044019801203440cc816c8003009400c95c10002007400680050b7e26ac22189a50295007600680190a4e00743b7894901b10076004801d011604ac0b6401d8012001408f801d001a00642068527000216fc2aa88e70a7a0374080818b21de02440d98148803b003424e8526803300640048005000216fc08f80cd01a20f9c0e4800d0b7e02a4052401980b20024002801d02da066400c83e702e50076004800d0a4e020c3b7929501b1006600680010b7e26ac005c443000b0024040807f017a02ec00d8019045a052c07f830c800300440128001001a00142934001801a149c000801d0226028c07d807502ae158c005930b00f6389a00ec00d0a4e002408f801d01161274087812b13f900760068527000213cc00e802715ae319403a81cb00f6066a013c1570ac64ab403d8ae1275e010a00ed02f03962b84632807502ae002e7168315220100060008c8101de142464b4009804a0024391800b003e00440079257254e05344b98dfb0cda385400e400b8012007c0058009001a1c8c02c93b9137e56fc00f801102e601e409081470076000c01385431c76359c24185a50292263c03a820a804f01640b98e8b0a7900865c180a4803b06147118f5702be4092005c3e507ce00b406781508013007c010800d004e046c1d38009014652a4085400980420074013800b0012003408d83a709e600a40e585910fd61f4c0178a971c862a52017c00d09e6072c2c887e9229e1bfc039402980420074013800b0012003408d83a7005e00c4014800103b200d2018c00d023613cc05b95bc805f008400e80270016002401b91c48053008400e8027001200a40174009801a046c1d384f3034e012c01f80310012083c0fe8011009100c60008b9900520102005c021001a009c08d83a7003a002c0d38031009600fc027800100522e62027c3a70205012ea5480a28063003408d81a7074e00fc018804198da00040258b988063003408d8009034e0e9c279820f03fa0674024400b801a009c08d801d0062002c039802f80420034013811b074e00bc051810b0082003c06a4041801a13cc020404b82fe) (ReplayFast.packedGroup 4 0x94008801f000a000c006800b000e002403a82bf02860002006c00d00ce001c00181890246050c16f94ed0f0a1e1c36687fb0fae12dc33a81ed0b91003600381430006048c5758b5903ee0b8c3c387d7014d00060008b3a80170004629400980022b32003c001000e000c00f8a4910361192003c003000e007c5334007800202c400280030036007c5754005804a0004085854d0015000e00a81430002000c08580130022041c092812f001200940008179077e00347b24003800200440078003002a004c0a18ed314da001c1a080cb05bd000e0008177002e001400480950005001600a8013003201cc00881230286001200dc00900ea000a00ac00100260054039800f00222d7c06380d30bee048c15c8098802b004c34f8007002a006c00e80110682044a00dc01b002a0d04003869f003b1b94475884c8037004400980db000e1f2408a40198002004c02e4015802a000400980110451004e00089210216004c34f8007003207f413040198002248400980ad002a050ca6140158002042c003869f04c1004e49081330002003c5694009804a0622002c1131fb227ca001c1c300b500060078025000a00042aa849d001a00249cf80030a8214cc0c581008007155424e800d10921334996811f072623f4104809c80030004009808f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38815 : (runProg 6 (evenMask 217) (s38815,get4 s38815 0) p38815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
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
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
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
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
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
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R (R Z7401 u28 28) u80 80),(R u1 Z4 1)⟩,⟨(R u26 Z882 26),Z4925,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1839 u52 52),(R Z5649 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2658,Z6810,Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4082,Z7547,(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R Z5063 u84 84),Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z5838,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z6905,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1378,Z5210,Z1378,Z1378⟩,⟨(R u12 Z2249 12),(R Z6338 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3323,Z7046,Z3323,Z3323⟩⟩,⟨⟨(R Z675 u30 30),Z4570,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5448,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2454,Z6724,Z2454,Z2454⟩,⟨Z3564,(R Z7194 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7439 u80 80),(R u65 Z26 65)⟩,⟨Z938,Z4979,Z938,Z938⟩,⟨(R u116 Z1860 116),Z5688,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2735,Z6838,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4115,(R Z7593 u28 28),Z290⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5865 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z6934 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4334 u107 107),Z7799,(R u12 Z453 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5245,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2282,Z6422,Z2282,Z2282⟩,⟨Z3375,(R Z7071 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4604 u107 107),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5479 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u128 128),Z6744,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3614,Z7227,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7471 u80 80),(R u1 Z43 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5001,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1937 38),(R Z5756 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2836,Z6862,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4155 u84 84) u107 107),Z7639,(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R (R Z5134 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2167,Z6006,Z2167,Z2167⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6955,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4443,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u29 Z1557 29),Z5276,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6534 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3451,Z7094,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z764 12),Z4675,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1760 u102 102),Z5591,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2570,(R Z6764 u80 80),Z2570,Z2570⟩,⟨Z3672,Z7267,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,Z7513,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R Z5038 u117 117),Z1083,Z1083⟩,⟨(R u7 Z1996 7),(R Z5785 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6887,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4196,Z7723,(R u7 Z340 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5172 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2202,Z6122,Z2202,Z2202⟩,⟨Z3231,(R Z6993 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z559 12),Z4489,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1603 u93 93),(R Z5303 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2406,Z6658,Z2406,Z2406⟩,⟨Z3509,Z7145,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),(R (R Z5621 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2632,(R Z6792 u80 80),Z2632,Z2632⟩,⟨Z3752,(R Z7300 u80 80),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R Z7412 u80 80),(R u1 Z13 1)⟩,⟨Z909,Z4931,Z909,Z909⟩,⟨(R u116 Z1847 116),Z5666,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),Z6814,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),Z7553,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5068 u84 84),Z1128,Z1128⟩,⟨(R u120 Z2073 120),(R Z5843 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2962 121),Z6913,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),(R Z7763 u28 28),(R u65 Z418 65)⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨Z2253,(R Z6362 u28 28),Z2253,Z2253⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩,⟨⟨Z683,Z4582,Z683,Z683⟩,⟨(R u1 Z1668 1),Z5453,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,Z6731,Z2461,Z2461⟩,⟨Z3570,(R Z7199 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R (R Z7446 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z958,Z4985,Z958,Z958⟩,⟨(R u116 Z1864 116),Z5693,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2744 u61 61),(R Z6843 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4120,Z7605,(R Z297 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5958,Z2141,Z2141⟩,⟨(R u57 Z3034 57),(R Z6938 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,Z4346,Z7812,Z484⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5251,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6438,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3385,(R Z7075 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4618 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1723 38),Z5492,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6749 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3619,Z7241,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨(R u29 Z1038 29),Z5016,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u38 Z1948 38),Z5768,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2850 u56 56),Z6866,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4167 u84 84),Z7673,(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5150 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,Z6026,Z2177,Z2177⟩,⟨(R u116 Z3117 116),Z6966,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4454 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5281 u107 107) u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6550 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3469,Z7102,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z776 12),Z4688,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1764 u102 102),Z5596,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2585 u58 58),Z6774,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3689,Z7273,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4051 u84 84),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5043 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2012 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4208,(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨Z1361,(R Z5177 u84 84),Z1361,Z1361⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨(R (R Z3235 u61 61) u64 64),Z7005,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4494,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1614,(R Z5309 u117 117),Z1614,Z1614⟩,⟨(R Z2423 u45 45),Z6690,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3525,Z7154,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z854 65),(R Z4908 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z5633,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2637 u52 52),(R Z6796 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3758,Z7320,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R Z7418 u80 80),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4954,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),Z5671,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6823,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5089 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u102 102),(R Z5849 u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,Z7772,(R u65 Z427 65)⟩,⟨Z1390,Z5221,Z1390,Z1390⟩,⟨(R u12 Z2257 12),Z6382,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3341,Z7059,Z3341,Z3341⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨(R u65 Z1689 65),Z5468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),Z6735,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,(R Z7205 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R (R Z7452 u28 28) u80 80),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z4990,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1908 109),(R Z5698 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 Z2781 62),Z6849,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4130 u84 84),Z7614,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,Z5974,Z2154,Z2154⟩,⟨(R u121 Z3055 121),Z6946,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4356 u117 117),Z7826,(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),Z5256,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u109 Z2322 109),Z6498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3425,Z7082,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1730 38),Z5498,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u57 Z2518 57),(R Z6754 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7248 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,Z7501,(R u65 Z67 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5022 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2859 120),Z6874,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4174 u84 84) u117 117),(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5155 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4466,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,Z5293,Z1586,Z1586⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6602,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3489,(R Z7118 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R u116 Z2598 116),(R Z6782 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3707,Z7287,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4056,(R Z7526 u28 28),(R u12 Z158 12)⟩,⟨Z1108,Z5049,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4218 u107 107),(R Z7741 u28 28),(R u71 Z366 71)⟩,⟨Z1368,(R Z5182 u84 84),Z1368,Z1368⟩,⟨Z2214,(R Z6194 u28 28),Z2214,Z2214⟩,⟨Z3257,(R Z7038 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u109 Z629 109),Z4508,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,⟨(R u109 Z2429 109),Z6715,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3531,Z7169,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z866 26),(R Z4914 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1822,Z5638,Z1822,Z1822⟩,⟨(R u116 Z2644 116),Z6800,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z7335,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R Z7428 u80 80),(R u65 Z21 65)⟩,⟨Z919,Z4960,Z919,Z919⟩,⟨(R u116 Z1856 116),(R (R Z5676 u107 107) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6832,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u38 Z267 38),Z4103,(R Z7589 u28 28),(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5858 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6927,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4318,Z7787,Z440⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨(R u12 Z2261 12),Z6406,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3357,Z7064,Z3357,Z3357⟩⟩,⟨⟨(R Z701 u80 80),(R Z4599 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5474 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6740,Z2481,Z2481⟩,⟨Z3594,Z7219,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7464 u80 80),(R u1 Z39 1)⟩,⟨Z976,Z4996,Z976,Z976⟩,⟨(R u38 Z1928 38),(R Z5704 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6857,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4142 u84 84),Z7627,(R u71 Z319 71)⟩,⟨Z1193,(R (R Z5129 u84 84) u107 107),Z1193,Z1193⟩,⟨(R Z2161 u58 58),(R Z5990 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,Z6950,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z496 12),Z4423,Z7845,(R u12 Z496 12)⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨(R u109 Z2336 109),Z6514,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3437,Z7088,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z5504 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7253 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3903 u84 84),Z7507,(R u65 Z71 65)⟩,⟨Z1077,(R Z5027 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5778,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u117 117),Z6882,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4184 u84 84),Z7701,(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5160 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6102,Z2194,Z2194⟩,⟨(R u126 Z3208 126),Z6983,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4478 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1598,Z5298,Z1598,Z1598⟩,⟨(R u126 Z2386 126),Z6626,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z7129 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R Z4715 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,Z5616,Z1787,Z1787⟩,⟨Z2613,(R Z6786 u80 80),Z2613,Z2613⟩,⟨Z3715,(R Z7295 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4071,Z7535,(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,Z5056,Z1118,Z1118⟩,⟨Z2030,(R Z5809 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4227,(R Z7745 u28 28),Z387⟩,⟨Z1373,(R (R Z5188 u84 84) u117 117),Z1373,Z1373⟩,⟨Z2245,(R (R Z6310 u28 28) u80 80),Z2245,Z2245⟩,⟨(R (R Z3261 u125 125) u128 128),Z7042,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4562,Z653,Z653⟩,⟨(R Z1654 u128 128),Z5442,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2437,Z6719,Z2437,Z2437⟩,⟨Z3546,(R Z7188 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z877,(R Z4919 u84 84),Z877,Z877⟩,⟨Z1829,(R Z5643 u117 117),Z1829,Z1829⟩,⟨(R u116 Z2648 116),Z6805,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3778,Z7342,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z7404 u80 80),(R u1 Z6 1)⟩,⟨(R u26 Z884 26),Z4927,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1842 u52 52),Z5652,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4083,Z7548,(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R (R Z5064 u84 84) u107 107),Z1125,Z1125⟩,⟨Z2061,(R Z5839 u117 117),Z2061,Z2061⟩,⟨(R u121 Z2956 121),Z6906,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4234,(R Z7753 u28 28),(R u1 Z402 1)⟩,⟨Z1379,Z5212,Z1379,Z1379⟩,⟨Z2250,Z6350,Z2250,Z2250⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨(R Z676 u30 30),Z4571,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨Z2455,Z6726,Z2455,Z2455⟩,⟨Z3566,(R Z7195 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R Z7440 u80 80),(R u65 Z27 65)⟩,⟨Z940,Z4981,Z940,Z940⟩,⟨(R u116 Z1861 116),(R Z5689 u117 117),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z294,Z4116,(R Z7594 u28 28),Z294⟩,⟨(R u71 Z1161 71),(R Z5101 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5868,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3031 57),(R Z6935 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4336 u107 107),Z7800,(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5246,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,Z6426,Z2285,Z2285⟩,⟨Z3378,(R (R Z7072 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4608 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5480 u107 107),Z1712,Z1712⟩,⟨(R (R Z2503 u80 80) u128 128),Z6745,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3615,(R Z7228 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R Z7479 u80 80),(R u1 Z44 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5012 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1939 38),(R (R Z5757 u107 107) u117 117),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2837,Z6863,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),(R Z4162 u84 84),(R Z7643 u28 28),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R Z5136 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,Z6010,Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z6958,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z509,Z4446,Z509,Z509⟩,⟨Z1560,(R Z5278 u107 107),Z1560,Z1560⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6538 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3454,(R Z7097 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z770 12),(R Z4679 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1761 u102 102),Z5592,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6767,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3674,Z7268,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,Z7515,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5788,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6888,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4203,Z7727,(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5173 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6126,Z2204,Z2204⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6994 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4490,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1604,Z5305,Z1604,Z1604⟩,⟨Z2407,Z6674,Z2407,Z2407⟩,⟨Z3510,Z7147,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5623 u107 107),Z1814,Z1814⟩,⟨Z2633,Z6793,Z2633,Z2633⟩,⟨Z3754,(R Z7302 u80 80),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R (R Z7413 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4933 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6818,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4088 u107 107),Z7557,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5069 u84 84) u117 117),Z1129,Z1129⟩,⟨Z2074,Z5845,Z2074,Z2074⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u117 117),(R Z7765 u28 28),(R u65 Z421 65)⟩,⟨Z1387,Z5217,Z1387,Z1387⟩,⟨Z2254,Z6366,Z2254,Z2254⟩,⟨Z3333,Z7055,Z3333,Z3333⟩⟩,⟨⟨Z684,Z4583,Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z5464 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6732,Z2463,Z2463⟩,⟨Z3572,Z7202,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7448 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z4986,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1866,(R Z5694 u117 117),Z1866,Z1866⟩,⟨Z2772,(R Z6844 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R Z298 u102 102),(R Z4122 u84 84),Z7607,(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5120 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2143,Z5962,Z2143,Z2143⟩,⟨(R u121 Z3045 121),(R Z6939 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4350,Z7814,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5252,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6450,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3386,(R Z7077 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4620 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1724 38),Z5494,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2507,Z6750,Z2507,Z2507⟩,⟨Z3620,Z7243,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7494,(R u65 Z64 65)⟩,⟨Z1046,(R Z5017 u117 117),Z1046,Z1046⟩,⟨(R u38 Z1949 38),Z5769,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 Z2856 120),Z6868,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4168 u84 84),Z7675,(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5151 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2180,Z6030,Z2180,Z2180⟩,⟨(R Z3120 u128 128),(R Z6972 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4462,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u29 Z1568 29),(R Z5283 u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 Z2364 62),(R Z6554 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,Z7103,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z777 12),Z4690,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1767,Z5597,Z1767,Z1767⟩,⟨(R (R Z2586 u52 52) u58 58),Z6775,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,Z7274,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4052 u84 84),(R Z7522 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),Z5045,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2013 71),(R Z5800 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2920 120),Z6892,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4214,(R Z7736 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5178 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2210,(R Z6174 u80 80),Z2210,Z2210⟩,⟨Z3254,Z7018,Z3254,Z3254⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4495,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u45 45),Z6698,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3527,Z7155,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z856 65),(R Z4909 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5634 u117 117),Z1818,Z1818⟩,⟨(R u116 Z2640 116),Z6797,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,(R Z7322 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7419 u80 80),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4956,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1853,(R Z5673 u107 107),Z1853,Z1853⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6825,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4098,Z7581,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5090 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6923,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,Z7777,(R u65 Z428 65)⟩,⟨Z1391,Z5235,Z1391,Z1391⟩,⟨(R u12 Z2258 12),Z6386,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3351,Z7060,Z3351,Z3351⟩⟩,⟨⟨Z696,(R Z4594 u107 107),Z696,Z696⟩,⟨(R u65 Z1692 65),(R Z5469 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2478 u64 64),Z6737,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3589,Z7211,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7457 u80 80),(R u1 Z36 1)⟩,⟨Z969,Z4992,Z969,Z969⟩,⟨(R (R Z1920 u102 102) u117 117),Z5700,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6851,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4137 u84 84),Z7615,(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R Z5125 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u58 58),Z5978,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3057 121),Z6947,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4362,Z7827,(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),Z5257,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u109 Z2325 109),Z6502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,Z7084,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1731 38),(R Z5499 u117 117),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2530,Z6755,Z2530,Z2530⟩,⟨Z3651,(R Z7249 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5023 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2860 120),Z6875,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4176 u84 84) u117 117),(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5156 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2187,(R Z6062 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6977,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4467,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1588,(R Z5294 u117 117),Z1588,Z1588⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6606,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3498,Z7123,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨(R u116 Z2599 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3708,Z7291,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4062,(R Z7527 u28 28),(R u12 Z159 12)⟩,⟨Z1113,Z5050,Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5805 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4219 u107 107),(R Z7742 u28 28),(R u71 Z367 71)⟩,⟨Z1369,(R (R Z5183 u84 84) u117 117),Z1369,Z1369⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨(R (R Z3258 u125 125) u128 128),Z7039,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z632 109),Z4510,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1634,Z5438,Z1634,Z1634⟩,⟨(R u109 Z2430 109),(R Z6716 u80 80),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3533,(R Z7173 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u26 Z869 26),(R Z4915 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1823,(R Z5639 u117 117),Z1823,Z1823⟩,⟨(R u116 Z2645 116),Z6801,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3773,Z7336,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R (R Z7434 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z921,Z4961,Z921,Z921⟩,⟨Z1857,(R Z5678 u107 107),Z1857,Z1857⟩,⟨Z2723,Z6833,Z2723,Z2723⟩⟩,⟨⟨Z268,(R Z4105 u117 117),(R Z7590 u28 28),Z268⟩,⟨(R u7 Z1146 7),(R Z5096 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2105 u45 45),(R Z5859 u117 117),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4322,Z7791,(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5241,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),(R Z6410 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3359,(R Z7068 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z702 u80 80),(R Z4600 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5475 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6741,Z2482,Z2482⟩,⟨Z3595,Z7220,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7465 u80 80),(R u1 Z40 1)⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨(R u38 Z1929 38),Z5707,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6858,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R Z7633 u28 28),(R u71 Z320 71)⟩,⟨Z1194,(R Z5131 u84 84),Z1194,Z1194⟩,⟨(R Z2162 u58 58),Z5994,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6952,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4430,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u29 Z1554 29),Z5272,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6518,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3443,Z7089,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z4667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5508,Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,(R Z7254 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3915,Z7508,Z88⟩,⟨Z1079,(R Z5028 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6884,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4186 u84 84),Z7708,(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2196,(R Z6110 u80 80),Z2196,Z2196⟩,⟨(R u126 Z3209 126),Z6985,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4480 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1600 u93 93),(R Z5299 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2390 126),Z6634,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7130 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z4716 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5618 u107 107),Z1788,Z1788⟩,⟨Z2625,(R Z6788 u80 80),Z2625,Z2625⟩,⟨Z3716,(R (R Z7297 u28 28) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4074,Z7539,(R Z189 u76 76)⟩,⟨Z1119,(R Z5058 u84 84),Z1119,Z1119⟩,⟨(R u38 Z2032 38),(R Z5810 u107 107),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z2951 121),Z6901,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4228,(R Z7747 u28 28),(R u1 Z389 1)⟩,⟨Z1374,(R (R Z5189 u84 84) u117 117),Z1374,Z1374⟩,⟨(R u12 Z2246 12),(R Z6322 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z654,Z4563,Z654,Z654⟩,⟨(R (R Z1655 u80 80) u128 128),Z5444,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2441 109),Z6720,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3547,(R Z7189 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u26 Z878 26),(R Z4920 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1831,Z5645,Z1831,Z1831⟩,⟨(R u116 Z2649 116),Z6807,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,(R Z7398 u80 80),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7405 u80 80),(R u1 Z7 1)⟩,⟨Z887,(R Z4928 u107 107),Z887,Z887⟩,⟨(R Z1843 u52 52),(R Z5663 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6812,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z194,Z4084,Z7549,Z194⟩,⟨Z1126,(R Z5066 u84 84),Z1126,Z1126⟩,⟨(R u120 Z2062 120),Z5841,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2957 121),(R Z6907 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4235,(R Z7754 u28 28),(R u1 Z405 1)⟩,⟨Z1381,(R Z5213 u107 107),Z1381,Z1381⟩,⟨(R u12 Z2251 12),Z6354,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩,⟨⟨(R Z677 u30 30),(R Z4575 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5450 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,Z6727,Z2458,Z2458⟩,⟨Z3568,(R Z7197 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R (R Z7444 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z942,(R Z4982 u107 107),Z942,Z942⟩,⟨Z1862,Z5691,Z1862,Z1862⟩,⟨(R Z2740 u61 61),(R Z6840 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z295 u102 102),Z4118,(R Z7596 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5115 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5871 u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3032 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4342,Z7802,(R u26 Z459 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5248,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2289 u107 107),Z6430,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3382,(R Z7073 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R Z4614 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1717 38),Z5488,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6747,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3616,Z7232,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7483 u80 80),(R u1 Z45 1)⟩,⟨Z1023,Z5014,Z1023,Z1023⟩,⟨(R u38 Z1945 38),(R Z5759 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2842,Z6864,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z326 71),(R Z4163 u84 84),Z7656,(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R Z5137 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2173,Z6014,Z2173,Z2173⟩,⟨(R u116 Z3106 116),(R Z6961 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z519,Z4450,Z519,Z519⟩,⟨Z1562,(R Z5279 u107 107),Z1562,Z1562⟩,⟨Z2348,(R Z6542 u28 28),Z2348,Z2348⟩,⟨Z3456,Z7099,Z3456,Z3456⟩⟩,⟨⟨(R u12 Z771 12),Z4686,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨(R (R Z2582 u52 52) u58 58),Z6771,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3675,Z7269,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,Z7516,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,Z5041,Z1089,Z1089⟩,⟨(R u71 Z2007 71),(R Z5796 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2914 120),Z6889,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4206,Z7729,(R u7 Z342 7)⟩,⟨Z1341,(R (R Z5174 u84 84) u117 117),Z1341,Z1341⟩,⟨Z2206,(R Z6130 u28 28),Z2206,Z2206⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6995 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4491,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1605 u93 93),Z5306,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2418,Z6678,Z2418,Z2418⟩,⟨Z3512,Z7148,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R Z4904 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z5624 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2634 u52 52),Z6794,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,(R Z7303 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R Z7416 u80 80),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4935,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,(R Z5668 u117 117),Z1849,Z1849⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6821,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,Z7563,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2075 120),Z5846,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6919,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4245,Z7769,(R u65 Z422 65)⟩,⟨Z1388,(R Z5218 u117 117),Z1388,Z1388⟩,⟨(R u12 Z2255 12),Z6370,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩,⟨⟨Z686,Z4584,Z686,Z686⟩,⟨(R u1 Z1674 1),Z5466,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2472,(R Z6733 u80 80),Z2472,Z2472⟩,⟨Z3574,Z7203,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7449 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4987 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6845 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4123 u84 84),Z7608,(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5121 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R u121 Z3046 121),(R Z6941 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4351,Z7823,(R Z488 u76 76)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5253,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6462,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3388,(R Z7078 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5495 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6751,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7244,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7497,(R u65 Z65 65)⟩,⟨Z1050,Z5019,Z1050,Z1050⟩,⟨(R u38 Z1950 38),(R Z5770 u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2857 120),Z6869,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),Z7682,(R u71 Z330 71)⟩,⟨Z1222,(R Z5152 u84 84),Z1222,Z1222⟩,⟨Z2183,Z6046,Z2183,Z2183⟩,⟨(R u62 Z3191 62),Z6974,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4463,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1584,(R Z5284 u107 107),Z1584,Z1584⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6566 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3475,(R Z7108 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z778,(R Z4695 u117 117),Z778,Z778⟩,⟨Z1768,(R Z5608 u107 107),Z1768,Z1768⟩,⟨(R u116 Z2589 116),(R Z6779 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,Z7275,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4054,(R Z7523 u28 28),Z141⟩,⟨(R Z1102 u30 30),Z5046,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R Z5801 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6893,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R Z7737 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5179 u84 84) u117 117),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨Z3255,Z7033,Z3255,Z3255⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5431,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,Z6713,Z2426,Z2426⟩,⟨Z3528,Z7163,Z3528,Z3528⟩⟩,⟨⟨Z859,(R Z4911 u84 84),Z859,Z859⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨(R u116 Z2642 116),Z6798,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,Z7332,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7420 u80 80),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4957 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R Z5674 u107 107),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2706 116),(R Z6829 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4099,Z7584,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4251,Z7778,(R u65 Z430 65)⟩,⟨Z1392,Z5237,Z1392,Z1392⟩,⟨Z2259,Z6390,Z2259,Z2259⟩,⟨Z3352,Z7061,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u80 80),(R Z4596 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1694 65),Z5471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z6738 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3591,Z7216,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7461 u80 80),(R u1 Z37 1)⟩,⟨Z971,(R Z4993 u107 107),Z971,Z971⟩,⟨(R u38 Z1925 38),Z5701,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2790 62),Z6852,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4138 u84 84),Z7617,(R u7 Z317 7)⟩,⟨Z1177,(R Z5126 u84 84),Z1177,Z1177⟩,⟨(R Z2159 u58 58),Z5982,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3059 121),Z6948,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4366,Z7839,(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z5268 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u109 Z2332 109),Z6506,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3433,(R Z7085 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R Z4658 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5501,Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,(R Z7250 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7503,(R u65 Z69 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5024 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5775 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z6878,Z2868,Z2868⟩⟩,⟨⟨Z334,(R Z4182 u84 84),(R Z7693 u28 28),Z334⟩,⟨(R Z1229 u84 84),(R (R Z5158 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2188,Z6070,Z2188,Z2188⟩,⟨(R u126 Z3206 126),Z6978,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4474,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1589,Z5296,Z1589,Z1589⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6610,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),Z4707,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R Z5613 u117 117),Z1779,Z1779⟩,⟨(R u116 Z2602 116),(R Z6784 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,(R Z7293 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4064,(R Z7528 u28 28),(R u12 Z161 12)⟩,⟨Z1114,(R Z5052 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5806 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6897,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4220 u107 107),(R Z7743 u28 28),(R u71 Z370 71)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨(R (R Z3259 u125 125) u128 128),Z7040,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4554 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,(R Z5439 u117 117),Z1637,Z1637⟩,⟨(R u109 Z2431 109),Z6717,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3534,Z7175,Z3534,Z3534⟩⟩,⟨⟨(R u26 Z873 26),(R Z4916 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1825,Z5641,Z1825,Z1825⟩,⟨(R u116 Z2646 116),Z6802,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3775,Z7337,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7436 u80 80),(R u65 Z23 65)⟩,⟨Z924,(R Z4962 u117 117),Z924,Z924⟩,⟨(R u116 Z1858 116),(R Z5679 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2729,Z6834,Z2729,Z2729⟩⟩,⟨⟨Z284,(R Z4108 u117 117),(R Z7591 u28 28),Z284⟩,⟨(R u7 Z1148 7),(R Z5097 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5862,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3022 57),(R Z6932 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4330,Z7793,(R u26 Z446 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5242,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2279,Z6414,Z2279,Z2279⟩,⟨Z3372,(R Z7069 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z703,(R Z4602 u107 107),Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5476 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6742,Z2485,Z2485⟩,⟨Z3596,Z7223,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7469 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4998 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1931 38),(R Z5754 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2816 126),Z6859,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4151 u84 84),Z7636,(R u71 Z321 71)⟩,⟨Z1199,(R Z5132 u84 84),Z1199,Z1199⟩,⟨Z2164,Z5998,Z2164,Z2164⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6953,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4431,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u29 Z1555 29),(R Z5273 u117 117),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6522,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6761,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3670,(R Z7256 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,Z7509,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,Z5036,Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2907 120),Z6885,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4187 u84 84),Z7713,(R u7 Z338 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5163 u84 84) u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6986,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4486,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1601 u93 93),Z5301,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2393 126),Z6638,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z7132 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R Z4720 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R Z5619 u107 107),Z1790,Z1790⟩,⟨Z2626,(R Z6789 u80 80),Z2626,Z2626⟩,⟨Z3719,(R Z7298 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4075,Z7541,(R Z190 u84 84)⟩,⟨Z1121,(R Z5060 u84 84),Z1121,Z1121⟩,⟨(R u38 Z2041 38),(R (R Z5812 u107 107) u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2952 121),(R Z6902 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R Z7749 u28 28),(R u1 Z392 1)⟩,⟨Z1375,(R Z5192 u84 84),Z1375,Z1375⟩,⟨Z2247,(R Z6330 u80 80),Z2247,Z2247⟩,⟨Z3318,Z7044,Z3318,Z3318⟩⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5445 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2443 109),(R Z6721 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3550,(R Z7191 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z879 26),Z4922,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1833,Z5646,Z1833,Z1833⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩,⟨Z3782,(R Z7399 u80 80),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R Z7407 u80 80),(R u1 Z12 1)⟩,⟨Z897,Z4930,Z897,Z897⟩,⟨Z1846,Z5665,Z1846,Z1846⟩,⟨(R u116 Z2694 116),Z6813,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4086 u107 107),Z7551,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5067 u84 84),Z1127,Z1127⟩,⟨(R u120 Z2064 120),Z5842,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R Z7759 u28 28),(R u65 Z415 65)⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨(R u12 Z2252 12),Z6358,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3327,Z7050,Z3327,Z3327⟩⟩,⟨⟨(R Z678 u30 30),(R Z4576 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),Z5452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6730,Z2459,Z2459⟩,⟨Z3569,(R Z7198 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z7445 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z943,Z4984,Z943,Z943⟩,⟨(R u116 Z1863 116),Z5692,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2741 u61 61),(R Z6841 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4119,Z7601,(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5117 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z6937 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,Z4344,Z7808,Z473⟩,⟨(R u29 Z1461 29),(R Z5249 u107 107),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6434,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3384,(R Z7074 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R Z4615 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1718 38),Z5489,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6748,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3618,Z7240,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7485 u80 80),(R u65 Z62 65)⟩,⟨(R u29 Z1032 29),Z5015,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u38 Z1946 38),(R Z5760 u107 107),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2848 u56 56),Z6865,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4166 u84 84),Z7663,(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5148 u84 84) u107 107),Z1210,Z1210⟩,⟨Z2175,Z6018,Z2175,Z2175⟩,⟨Z3107,Z6965,Z3107,Z3107⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨Z1563,(R Z5280 u107 107),Z1563,Z1563⟩,⟨(R u62 Z2360 62),(R Z6546 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7101,Z3458,Z3458⟩⟩,⟨⟨Z774,Z4687,Z774,Z774⟩,⟨(R Z1763 u102 102),(R Z5594 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6772,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3677,Z7271,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4050 u84 84),Z7517,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,Z5042,Z1095,Z1095⟩,⟨(R u71 Z2010 71),(R Z5797 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6890,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4207,(R Z7733 u28 28),(R u7 Z343 7)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4492,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1606,(R Z5308 u117 117),Z1606,Z1606⟩,⟨Z2420,Z6686,Z2420,Z2420⟩,⟨Z3519,Z7153,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4906 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),Z5632,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2635 u52 52),Z6795,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3757,Z7308,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R Z7417 u80 80),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z4953,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1850 116),Z5670,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2700 116),Z6822,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4095,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5072 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2076 120),(R Z5848 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,Z7771,(R u65 Z424 65)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨Z2256,Z6374,Z2256,Z2256⟩,⟨Z3339,(R Z7058 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z687,Z4586,Z687,Z687⟩,⟨(R u1 Z1675 1),Z5467,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),Z6734,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,Z7204,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R (R Z7450 u28 28) u80 80),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z4989,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u45 45),Z5697,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6847 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4124 u84 84),Z7613,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5122 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z5970 u80 80),Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z6942 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4354 u117 117),Z7824,(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5254 u117 117),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2294 u76 76),(R Z6494 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3390,(R Z7079 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4651,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1729 38),Z5497,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2512 57),Z6753,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,Z7245,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z7498,(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5020,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5772,Z1977,Z1977⟩,⟨(R u120 Z2858 120),Z6870,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4171 u84 84),Z7684,(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R Z5153 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2185,Z6054,Z2185,Z2185⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6975,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4464,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1585,Z5292,Z1585,Z1585⟩,⟨(R u62 Z2367 62),Z6586,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3488,Z7112,Z3488,Z3488⟩⟩,⟨⟨Z782,Z4702,Z782,Z782⟩,⟨Z1770,Z5610,Z1770,Z1770⟩,⟨(R u116 Z2590 116),(R Z6780 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3703,Z7283,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4055,(R Z7524 u28 28),(R u12 Z155 12)⟩,⟨Z1103,(R Z5047 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5802 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6894,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R Z7740 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5181 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2213,Z6182,Z2213,Z2213⟩,⟨Z3256,Z7037,Z3256,Z3256⟩⟩,⟨⟨(R Z621 u45 45),Z4507,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5434 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u45 45),Z6714,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3530,Z7167,Z3530,Z3530⟩⟩,⟨⟨Z864,(R (R Z4912 u84 84) u107 107),Z864,Z864⟩,⟨Z1820,Z5637,Z1820,Z1820⟩,⟨(R u116 Z2643 116),Z6799,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,(R Z7333 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R Z7427 u80 80),(R u65 Z20 65)⟩,⟨Z917,Z4959,Z917,Z917⟩,⟨Z1855,(R Z5675 u107 107),Z1855,Z1855⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6831,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z247,Z4102,(R Z7588 u28 28),Z247⟩,⟨(R u7 Z1143 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z5856,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z6925,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,Z7783,(R u65 Z431 65)⟩,⟨Z1393,(R Z5238 u107 107),Z1393,Z1393⟩,⟨(R u12 Z2260 12),Z6402,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R Z700 u80 80),(R Z4598 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1695 65),Z5472,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),Z6739,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3593,(R Z7217 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7463 u80 80),(R u1 Z38 1)⟩,⟨Z973,Z4995,Z973,Z973⟩,⟨(R u38 Z1927 38),(R Z5703 u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6856,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4139 u84 84),Z7623,(R u71 Z318 71)⟩,⟨Z1182,(R Z5128 u84 84),Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z5986,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3069 u107 107),(R Z6949 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z493,Z4422,Z7843,Z493⟩,⟨(R (R Z1547 u90 90) u93 93),Z5270,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u109 Z2334 109),Z6510,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3434,Z7087,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),(R Z4660 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5502,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7252 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,Z7506,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5025 u107 107) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z6880,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z335 7),(R Z4183 u84 84),(R Z7696 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,Z6082,Z2191,Z2191⟩,⟨(R u126 Z3207 126),(R Z6982 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4476,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1597,Z5297,Z1597,Z1597⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6614,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3501,(R Z7128 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z4714 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5615,Z1782,Z1782⟩,⟨Z2611,(R Z6785 u80 80),Z2611,Z2611⟩,⟨Z3713,(R Z7294 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z164,Z4070,(R Z7530 u28 28),Z164⟩,⟨Z1116,(R Z5053 u117 117),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6898,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z386 u80 80),Z4226,(R Z7744 u28 28),(R Z386 u80 80)⟩,⟨Z1372,(R Z5186 u84 84),Z1372,Z1372⟩,⟨Z2244,(R Z6294 u80 80),Z2244,Z2244⟩,⟨(R (R Z3260 u125 125) u128 128),Z7041,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z652,(R Z4556 u107 107),Z652,Z652⟩,⟨Z1643,Z5441,Z1643,Z1643⟩,⟨Z2435,Z6718,Z2435,Z2435⟩,⟨Z3545,Z7176,Z3545,Z3545⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4917 u84 84) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1827,Z5642,Z1827,Z1827⟩,⟨(R u116 Z2647 116),Z6803,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3776,Z7338,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7437 u80 80),(R u65 Z25 65)⟩,⟨Z926,Z4964,Z926,Z926⟩,⟨Z1859,Z5687,Z1859,Z1859⟩,⟨Z2731,Z6835,Z2731,Z2731⟩⟩,⟨⟨Z287,Z4114,(R Z7592 u28 28),Z287⟩,⟨(R u7 Z1149 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5864 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z6933 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4332,Z7798,(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5243 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2280,Z6418,Z2280,Z2280⟩,⟨Z3373,(R Z7070 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z704 u80 80),(R Z4603 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6743,Z2491,Z2491⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7470 u80 80),(R u1 Z42 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5000,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1936 38),(R Z5755 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2825,Z6860,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4154 u84 84) u107 107),Z7637,(R u71 Z322 71)⟩,⟨Z1203,(R Z5133 u84 84),Z1203,Z1203⟩,⟨Z2166,Z6002,Z2166,Z2166⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6954,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4434 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u29 Z1556 29),Z5275,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6530,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3449,Z7091,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),Z4674,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u102 102),(R Z5589 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2560,Z6763,Z2560,Z2560⟩,⟨Z3671,Z7265,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3939 u107 107),(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5784 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2908 120),(R Z6886 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4194,Z7714,(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5164 u84 84) u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6118,Z2200,Z2200⟩,⟨Z3211,Z6988,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z557 12),Z4488,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1602 u93 93),Z5302,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,⟨Z3508,(R Z7133 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z845 65),Z4729,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5620 u107 107),Z1791,Z1791⟩,⟨Z2629,(R Z6790 u80 80),Z2629,Z2629⟩,⟨Z3722,(R Z7299 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4081,Z7542,(R (R Z191 u76 76) u84 84)⟩,⟨Z1123,(R Z5061 u84 84),Z1123,Z1123⟩,⟨(R u38 Z2045 38),(R Z5816 u107 107),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u121 Z2953 121),Z6903,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4231,(R Z7750 u28 28),(R u1 Z396 1)⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨Z2248,(R Z6334 u80 80),Z2248,Z2248⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4567,Z663,Z663⟩,⟨(R (R Z1657 u80 80) u128 128),Z5447,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2452 u107 107),Z6723,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,(R (R Z7192 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z881 26),Z4924,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1836,(R Z5648 u117 117),Z1836,Z1836⟩,⟨Z2656,Z6809,Z2656,Z2656⟩,⟨Z3783,(R Z7400 u80 80),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38815 ok38815)
