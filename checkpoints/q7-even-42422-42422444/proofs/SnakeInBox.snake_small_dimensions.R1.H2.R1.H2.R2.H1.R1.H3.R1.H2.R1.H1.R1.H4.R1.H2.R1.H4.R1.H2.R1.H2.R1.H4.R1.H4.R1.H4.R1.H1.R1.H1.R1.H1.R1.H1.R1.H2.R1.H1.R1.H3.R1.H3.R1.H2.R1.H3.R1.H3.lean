import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440973) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1035933474257109016) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 16443179131) (lf 7047028807) (lf 7047028807)) (node (lf 8121032807) (lf 999900282278887444) (lf 8121032807) (lf 8121032807))) (node (node (lf 112709673787525) (lf 3473785) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 9150485866255372320796) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 134704671277094) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7305631313796454940698) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 900825484362317888) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103914386186389) (lf 123151745466379) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1117004865827668044) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890961617) (lf 7453367388276404027404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326235) (lf 8781541988576371720240) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 827429) (lf 5772050456) (lf 827429) (lf 827429)) (node (lf 8560262142083443769540) (lf 792714906532446228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638249672) (lf 8191291198819703324692) (lf 15638249672) (lf 15638249672))) (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 8486484144393913319452) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1103509463866605616) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8560226083593100328986) (lf 1859763) (lf 1859763))) (node (node (lf 10470203524) (lf 918839882200645643) (lf 10470203524) (lf 10470203524)) (node (lf 855786745484361882) (lf 1116998268757917760) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 8781325796003048243212) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067201) (lf 828755801064947750) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302559) (lf 1144034160575987723) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 6711590996) (lf 14161584323) (lf 14161584323)) (node (lf 13060754226330580041762) (lf 6493929535256949604372) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3457321) (lf 118760544862278) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 7046832165) (lf 1144034160575987736) (lf 7046832165) (lf 7046832165)) (node (lf 14698537163) (lf 1103489670912180246) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 7674584207470803320854) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 9328820248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 9150449853951027707962) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 118760007491646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 8560036935707285307424) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 1144019866924613643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575611) (lf 8043699260418551283784) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451407) (lf 7305631306099873546252) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 8191237165519779430438) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1144050653854679160) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1144040757645852756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 7305631310497920057364) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506491) (lf 972885284402790462) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598041) (lf 3309935) (lf 598041) (lf 598041)) (node (lf 12685025451) (lf 9150422815860589019164) (lf 12685025451) (lf 12685025451)) (node (lf 121510062301387) (lf 134702523777060) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976913) (lf 1044936278686892054) (lf 7449976913) (lf 7449976913))) (node (node (lf 14027071633) (lf 85770967351324) (lf 14027071633) (lf 14027071633)) (node (lf 16577405079) (lf 1035930175722389562) (lf 16577405079) (lf 16577405079)) (node (lf 186922681647124) (lf 1103512764549021776) (lf 186922681647124) (lf 186922681647124)) (node (lf 9445854496202495295672) (lf 8560226086891635212320) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618171440365453450) (lf 9060401236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371810785588751483038) (lf 1144024264971305032) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144036915530023070) (lf 8191120057635816423436) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326223) (lf 1044953872215113770) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919787536) (lf 900822184887795736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736550504854519879) (lf 1117012562409193562) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407143526567) (lf 972868788909555732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195205) (lf 972891882009526342) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 109956800512024) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1103475376589717516) (lf 7047094345) (lf 7047094345)) (node (lf 7047274569) (lf 7305793440084505690132) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537246853) (lf 3219847) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 9371864809538799108124) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1103512761730449446) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7674611231267590848538) (lf 811091) (lf 811091))) (node (node (lf 5704425491) (lf 102263910203450) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957843482) (lf 918839883811356736) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 7674512144379207122956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 936849888569327652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914654638229) (lf 136348502523990) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197695649) (lf 1144026463994560588) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 8191246158425383026700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 1044953872617766960) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 6912532515) (lf 126450682986520) (lf 6912532515) (lf 6912532515)) (node (lf 1044953874766045382) (lf 1103489670777962516) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040878283) (lf 1044953870738718740) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302673) (lf 126452897726475) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 9371954881531346681884) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 134703463465030) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044749778962) (lf 105558888153099) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1581245) (lf 9150566950839874437184) (lf 1581245) (lf 1581245)) (node (lf 14832853197) (lf 828747003226963980) (lf 14832853197) (lf 14832853197)) (node (lf 1157564758855778496) (lf 8560081975002093977638) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 6375612447) (lf 1035951066443415563) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 119853479051348) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 972859992816402452) (lf 1859779) (lf 1859779)) (node (lf 3260715) (lf 936859785516154954) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1144037459110920216) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 765696607303057434) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 828753600967917590) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 123154362794008) (lf 3288473613) (lf 3288473613)) (node (lf 20669939748) (lf 8043681238323460374586) (lf 20669939748) (lf 20669939748)) (node (lf 1008921229322158224) (lf 134704671522884) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924214) (lf 972874287273082912) (lf 25233924214) (lf 25233924214))) (node (node (lf 87421711769747) (lf 109957874253835) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575599) (lf 9371864833728054919240) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 6494001588452941152268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 864776894657298456) (lf 14966841503) (lf 14966841503)) (node (lf 112163609419970) (lf 123152013983830) (lf 112163609419970) (lf 112163609419970)) (node (lf 108203214782563847118798918) (lf 8560009907512451268628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244351) (lf 7674737355146901635140) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 12685025445) (lf 864776896133988380) (lf 12685025445) (lf 12685025445)) (node (lf 121510062301381) (lf 1103509463061299236) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 8560172038198548529174) (lf 7449747505) (lf 7449747505))) (node (node (lf 1543675923) (lf 85767678558219) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 1116994970223034426) (lf 12819161239) (lf 12819161239)) (node (lf 47834326425623) (lf 134706148081774) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 6494001601647080685604) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236557) (lf 123154631229524) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9150566955237920948296) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457250336) (lf 7231916387398939181068) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 936849889374634032) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893777) (lf 981886979388424216) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 1035951066443448416) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 828759098391920660) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 1071975471858434118) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1144024264971190296) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 1103512759985618956) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 8560172037099036901396) (lf 8121032805) (lf 8121032805))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 1035913683047972892) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1103486374122078256) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 936849887898239002) (lf 2023669) (lf 2023669))) (node (node (lf 5704491029) (lf 1008908580172857402) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648923) (lf 981890277923520576) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350171) (lf 8781316788803793485836) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203773386943) (lf 1071957877390688292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914386137229) (lf 1008926169741606923) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 9150593979034708475980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005191840) (lf 8191264172823892541452) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 999903583229689918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 123151745466392) (lf 15503581351) (lf 15503581351)) (node (lf 12175202411205714526218) (lf 118757188919316) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761226) (lf 6493974572352735019030) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433739) (lf 102263641554968) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 9150620974244193681436) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 114361558327376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 972867690203217952) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871553228934) (lf 1008911876090232843) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244527) (lf 9371954901322555981888) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 7674539165976971395084) (lf 14832738461) (lf 14832738461)) (node (lf 3227907) (lf 909828290939273254) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1144037459110920203) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 123152013983828) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 6125012668180596998164) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 1044949475108126800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 12550791339) (lf 1144040757645852696) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162629) (lf 1103472079396962336) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 828759098526138390) (lf 16040911055) (lf 16040911055))) (node (node (lf 663569) (lf 126452897726488) (lf 663569) (lf 663569)) (node (lf 12819308723) (lf 918836584202731578) (lf 12819308723) (lf 12819308723)) (node (lf 6107603027) (lf 1103496271203270726) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 936849888300892192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 120407060603027) (lf 112155958018059) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 109957874352200) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 8560036924712169029644) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260685) (lf 1044953871946678310) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732825) (lf 85767678558232) (lf 35736342732825) (lf 35736342732825)) (node (lf 112163408068740) (lf 136347495727190) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608643239) (lf 828752501322055700) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375425) (lf 8560199085085080240196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 103365905563812) (lf 9150449837458353291292) (lf 103365905563812) (lf 103365905563812)) (node (lf 990906280989769924) (lf 1103478676869480486) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7047094321) (lf 8560226081394077073430) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812127763) (lf 85768618082315) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 9371927876426256826426) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136904298930377) (lf 5534689831825006821388) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105533) (lf 972868789983297572) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635348) (lf 126450682986507) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421873) (lf 9150593976835685220424) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556703776) (lf 909828289194442764) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293463) (lf 1071957878195994672) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745649808) (lf 1116994970222805016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177416278150) (lf 9371981940512506298464) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8781695141208057757862) (lf 972874286467776532) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342663) (lf 8560289163674697580624) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 112156897542168) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 720657312494387220) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 8560181044298291658772) (lf 860233) (lf 860233))) (node (node (lf 253963) (lf 3359103) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 1008892084881113116) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7674728324857902694426) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 1116994970222805003) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221098) (lf 1116998268757901376) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 7305586270103599759372) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708313116862) (lf 8560181053094384680996) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117414157133615939732) (lf 1035947767908483083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033730115) (lf 1144026463994675276) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 8781695091172493295628) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 118760410644548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 172037) (lf 3342687) (lf 172037) (lf 172037)) (node (lf 401447) (lf 139646433148952) (lf 401447) (lf 401447)) (node (lf 13893214411) (lf 1103472078725873686) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 972865490508840982) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695879) (lf 112159246352408) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 864793388674187322) (lf 483379) (lf 483379)) (node (lf 123709085556937) (lf 134705745166440) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 7305658338692754096160) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 1035933474257109003) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 9150620994035402981440) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 6051252709085342334988) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 139647037456484) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 126450683117652) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568224772871192612) (lf 6051252713483388846100) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 130856380727406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 837755298235498524) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386380) (lf 134704671227936) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452495) (lf 882806692101259286) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715085) (lf 837755301658050588) (lf 10805715085) (lf 10805715085)) (node (lf 12819308695) (lf 9371864826031473524794) (lf 12819308695) (lf 12819308695)) (node (lf 14698569875) (lf 1103512763877933126) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 7305766425083811184672) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868947) (lf 112159514984524) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 981894675970048072) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 972885283060613162) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 1035913683047514136) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 1008926170010091610) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 6494001592850987663380) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506497) (lf 999917877686157380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103365905514636) (lf 900805693153017884) (lf 103365905514636) (lf 103365905514636)) (node (lf 990906280989720716) (lf 1103489671985922086) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1657384043480219696) (lf 8560289131788860375062) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14161191059) (lf 1144000076319801372) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 9150620990736868098106) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16644776136) (lf 6124985642184786214924) (lf 16644776136) (lf 16644776136)) (node (lf 140753864720572) (lf 7231916400593078714404) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 88521223397525) (lf 139646433132555) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1144024264971419720) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490649) (lf 7305766414088694906892) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195163) (lf 8560172052492199690288) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079184) (lf 105558888153112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259987013) (lf 1144050653250650212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 891813891221798932) (lf 1908841) (lf 1908841)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 1116998268757737496) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874309) (lf 134703731400778) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1044936278552674324) (lf 7047274569) (lf 7047274569))) (node (node (lf 10537279629) (lf 3506553) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 918820091528314908) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 118758396878886) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 7674566195271317061658) (lf 1007715) (lf 1007715))) (node (node (lf 14161240211) (lf 918836587893719098) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 900825485301841984) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 7231790286609372577804) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 855785095276511268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914386186381) (lf 6711590923) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 1144026463994544204) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890961569) (lf 8191237151226128269324) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 972891880533131312) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 6778298373) (lf 119852807913496) (lf 6778298373) (lf 6778298373)) (node (lf 972891882211819716) (lf 134702523645972) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093896) (lf 8560226080294565445652) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9961593105864873607178) (lf 3506559) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040583343) (lf 9150566931048665137180) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1103512762401538096) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8781587012478017601562) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 105562176651328) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 8265123235300205346880) (lf 12953559227) (lf 12953559227)) (node (lf 990912328639266970) (lf 6051225687487578062860) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018081) (lf 828759099599880230) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846491) (lf 123154362826848) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 126450683002964) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 828744804740546580) (lf 1892579) (lf 1892579)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 860197) (lf 123152013983768) (lf 860197) (lf 860197)) (node (lf 14698504387) (lf 1103496267982045206) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 972867689532129302) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 9060401176) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 7527172404258653405242) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 1103509464806129726) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 7305676353091263610912) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 109960223162440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 918844281857867848) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 7674566187574735667212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 8560172046994641551398) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1144050653250650123) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1144050653250650196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 8191237178713918963774) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989885655154692) (lf 3375473) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11879669901) (lf 9371783744745506291740) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082829) (lf 1103486373316771876) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 7305793441184017317910) (lf 7449976881) (lf 7449976881))) (node (node (lf 14027202705) (lf 85767544340491) (lf 14027202705) (lf 14027202705)) (node (lf 12819259559) (lf 1116994970223018042) (lf 12819259559) (lf 12819259559)) (node (lf 1531270608053633044) (lf 134705074339934) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040507) (lf 999917875270238240) (lf 1040507) (lf 1040507))) (node (node (lf 8043618172539877081226) (lf 5772050443) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 8265123239698251857992) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8560054939110678544396) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 855785096081817648) (lf 3178773) (lf 3178773))) (node (node (lf 106113677910173) (lf 918836583665713176) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504854511682) (lf 1144034160576069722) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 127008828350631) (lf 8191102047635353419796) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227973) (lf 8560226107782356140102) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 981894675969933336) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077023300) (lf 1103478675124649996) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121032805) (lf 7674728321559367811092) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 85767679016988) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7674638252865355120666) (lf 811059) (lf 811059))) (node (node (lf 1946361877) (lf 102263641784378) (lf 1946361877) (lf 1946361877)) (node (lf 11585104749883086422042) (lf 8486421113790339317824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 972858892767887372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388959) (lf 118759605174308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682645) (lf 136347495612427) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197630113) (lf 981896875664425036) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441441) (lf 8560181039900245147660) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490077) (lf 1071975470382039088) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 1324114368627269666) (lf 136347495596056) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1044953874766045380) (lf 1103490770289606676) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040878251) (lf 1071975468502990868) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433745) (lf 85770966892568) (lf 1433745) (lf 1433745)) (node (lf 401455) (lf 1035913683048103964) (lf 401455) (lf 401455)) (node (lf 6510223437) (lf 108864000188486) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047977422454807) (lf 981890277923356683) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12953559197) (lf 1008911876358930496) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 7010456379322219577356) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1035947767908483156) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 8191029990041315360788) (lf 1859747) (lf 1859747)) (node (lf 3309867) (lf 999910180299456586) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 126450683117592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 909811795379175450) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 972868789043773462) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 123151744958475) (lf 5435957261) (lf 5435957261)) (node (lf 20669939732) (lf 900822186766958650) (lf 20669939732) (lf 20669939732)) (node (lf 1008921229187940496) (lf 118760410144836) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25233924200) (lf 8560081971703559094304) (lf 25233924200) (lf 25233924200))) (node (node (lf 102815008792731) (lf 1117002667811340360) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 109956934828104) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 828753600296828940) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 972891879862042662) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 900805692213133336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 918844288368394372) (lf 1117015860944044118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 8781370836397368541204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 972886384317087812) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 11879620749) (lf 8043645193033766928412) (lf 11879620749) (lf 11879620749)) (node (lf 114912724033677) (lf 1044925281758674980) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 7674737329858134196246) (lf 7315726417) (lf 7315726417))) (node (node (lf 1812111379) (lf 981870486713761803) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 981886980059775034) (lf 16577454247) (lf 16577454247)) (node (lf 52232641372183) (lf 130856380227694) (lf 52232641372183) (lf 52232641372183)) (node (lf 25502367852) (lf 828753601907441700) (lf 25502367852) (lf 25502367852))) (node (node (lf 15944730714125) (lf 9060515924) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 9371927884122838220872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818464) (lf 7453277316283856453644) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 118759605272624) (lf 3211543) (lf 3211543))) (node (node (lf 123705863938193) (lf 1008908577555300376) (lf 123705863938193) (lf 123705863938193)) (node (lf 927851487757353094) (lf 1117015860944076896) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805189808295) (lf 7010555462912068419604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 8560226109981379395658) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375445) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12013854883) (lf 112155823800344) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 1103464382010146836) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 7674737328758622568468) (lf 7047258185) (lf 7047258185))) (node (node (lf 139275) (lf 3473789) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 1116978477548601372) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1103489672657010736) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 999900282681540634) (lf 2007267) (lf 2007267))) (node (node (lf 5704425477) (lf 102261292744715) (lf 5704425477) (lf 5704425477)) (node (lf 105015911276699) (lf 1008911876090396736) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 6272568601973985820684) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708850118878) (lf 7674728330355460833316) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 121506572181645) (lf 1008926172627337306) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602263833815416992) (lf 9371954907919625748556) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 8560199054298754662412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 891820490707484740) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 6711590936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500821782538) (lf 1103509461987557396) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15973761194) (lf 828750302432985110) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695883) (lf 102258473893899) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 9371981903129110954012) (lf 12953460881) (lf 12953460881)) (node (lf 114912858317001) (lf 16443441336) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 8560027928508030550048) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768341) (lf 105562176782400) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244511) (lf 1035933474257403968) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 972862191302819852) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 126450683117579) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 1035951066443415636) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134568226422340206660) (lf 828747003763834900) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3473717) (lf 1071971072872398928) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 1433771) (lf 1144050653250650136) (lf 1433771) (lf 1433771)) (node (lf 44535388872717) (lf 1103473178908606496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 7674638250666331865110) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 136348502523928) (lf 3288604689) (lf 3288604689)) (node (lf 12416606375) (lf 8043699252721969889338) (lf 12416606375) (lf 12416606375)) (node (lf 6107619411) (lf 134704671539270) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 999900283084193824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 981896874993221643) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 1035937872303784008) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612367) (lf 8781397853597086302220) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293453) (lf 1071975469710950438) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 981870486713761816) (lf 53328528777241) (lf 53328528777241)) (node (lf 112163609419908) (lf 139646433263702) (lf 112163609419908) (lf 112163609419908)) (node (lf 135805726957799) (lf 7674584206371291693076) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408193) (lf 972891881875308612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1400971) (lf 3424627) (lf 1400971) (lf 1400971)) (node (lf 96768433094796) (lf 9371810766343270563868) (lf 96768433094796) (lf 96768433094796)) (node (lf 936861435992506508) (lf 134702523793446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657385143260479568) (lf 999917874599149590) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134659219) (lf 1035913683047514123) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 1008908577824047162) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354476007624) (lf 5682263784414951669772) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007261) (lf 8191102056431446442020) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635340) (lf 136348502523988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421857) (lf 9371954905720602493000) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212121) (lf 936849886958714892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 7305793455477668479024) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505680) (lf 1144016568389681176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177349128326) (lf 9372063005305799114848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 8560081965106489327636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457353) (lf 8781650092559614853200) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 1035940071326973976) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 1103472078591655956) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 7674755343157132083220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 85768618557468) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 134704671359024) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 8560172040397571784730) (lf 2023635) (lf 2023635))) (node (node (lf 10470203538) (lf 1144016568994218042) (lf 10470203538) (lf 10470203538)) (node (lf 855787295844221082) (lf 1144019866924777536) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 7453160222693544607756) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 972891879727824932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8117414157133615939724) (lf 1117012562409111563) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 9150621000632472748108) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 5903633724897170210836) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 999906881764573252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 7046832167) (lf 1008926169741606936) (lf 7046832167) (lf 7046832167)) (node (lf 120410282221763) (lf 1103473178237517846) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 8191075027137100775446) (lf 893029) (lf 893029))) (node (node (lf 1433759) (lf 112155286503435) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 8043645209526441345082) (lf 3959840803) (lf 3959840803)) (node (lf 114912724066449) (lf 127555697860712) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040055) (lf 7674593220167616217120) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685140) (lf 1116998269764829248) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11732417495893935505438) (lf 9372062987713613070400) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001951) (lf 6125039685380314759180) (lf 53332690001951) (lf 53332690001951)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 136347495727188) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568226422339960868) (lf 6125039689778361270292) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391803) (lf 1044957171689521246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 8043618171436002656284) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 1103509462792863776) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 936849887629803542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 837755296490422283) (lf 11879456909) (lf 11879456909)) (node (lf 16577454265) (lf 102260353433658) (lf 16577454265) (lf 16577454265)) (node (lf 119860928987282) (lf 1103509465611436106) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360888) (lf 7305793446681575456800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 1035940071326973963) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 1008916274136924232) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479582) (lf 7453250294686092181516) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244303) (lf 8560172049193664806954) (lf 3244303) (lf 3244303))) (node (node (lf 87045020344130017658339344) (lf 1116978477548142616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687948871) (lf 8486511200076538052698) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 828753600833699860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 1044953873959944260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1103490771497566246) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 6051252716781923729434) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 1144000075715018763) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 9372062984415078187066) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007624) (lf 6272559594774731063308) (lf 136354476007624) (lf 136354476007624)) (node (lf 2089087) (lf 7305703376888051138596) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 119855827861590) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 9150620998433449492552) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179297) (lf 7453340366678639755276) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 7674737344151785357360) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453062800) (lf 981890277923356696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4899528773) (lf 9372063008604333998182) (lf 4899528773) (lf 4899528773)) (node (lf 7047274597) (lf 909828289731313684) (lf 7047274597) (lf 7047274597)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 1144019866924613656) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 1103463281961631756) (lf 5436416069) (lf 5436416069)) (node (lf 860263) (lf 1071957876316946452) (lf 860263) (lf 860263))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 8043699236229295472668) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1103503965637296166) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 828753601236353050) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 102263641767994) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 9150485886046581620800) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 7305577262904345001996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 882806693040783396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 121506572230797) (lf 126452897726550) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 112156897624140) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 7453376395475658784780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 8560226095687728234544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 11074289796) (lf 123151745450008) (lf 11074289796) (lf 11074289796)) (node (lf 1044949476249747652) (lf 101165002874900) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 8781587009179482718228) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 3539327) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 1008892085149630492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 134703329247300) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 1044953871141371930) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830836387863) (lf 105558753935371) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548475) (lf 981890278594658368) (lf 1548475) (lf 1548475)) (node (lf 999919527894007962) (lf 6125012663782550487052) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018049) (lf 7305703377987562766374) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846487) (lf 123152013983755) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 136347495612500) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 7231799298206673846292) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 1044943977549987910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 860209) (lf 1035951066443415576) (lf 860209) (lf 860209)) (node (lf 8043708269824413548682) (lf 134704671146006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 8560027923010472411158) (lf 7449927759) (lf 7449927759))) (node (node (lf 139277) (lf 119855827861528) (lf 139277) (lf 139277)) (node (lf 12550824099) (lf 900822185693216826) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1103490773510832196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 206716307161192) (lf 7305703374689027883040) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 109960223178824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 8486421118188385828936) (lf 106115691405471) (lf 106115691405471)) (node (lf 105784551419033653416149022) (lf 7453223273088327909388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1144050654123114616) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 119853479051350) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 972865490374623252) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162431) (lf 8560172060188781084734) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 12684976293) (lf 7379562406379015110684) (lf 12684976293) (lf 12684976293)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 7674728322658879438870) (lf 7449944145) (lf 7449944145))) (node (node (lf 936845490254913676) (lf 85771235786780) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819259543) (lf 1144016568389894202) (lf 12819259543) (lf 12819259543)) (node (lf 186922681532436) (lf 134705745428584) (lf 186922681532436) (lf 186922681532436)) (node (lf 1007707) (lf 1044953871544025120) (lf 1007707) (lf 1007707))) (node (node (lf 1286173) (lf 119852807913483) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 981894676641169480) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 8781415867995595816972) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 882806693846089776) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 102260219002904) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 9150621008329054142554) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 8560036929110215540756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293509) (lf 999917877820375110) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 109957874253848) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 134702523580428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 972885281584218132) (lf 7047258185) (lf 7047258185))) (node (node (lf 13758472325) (lf 3391869) (lf 13758472325) (lf 13758472325)) (node (lf 7449468967) (lf 981870486714220572) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 134702523875376) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 882806692369694746) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 102260353220619) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559979) (lf 9371864829330008408128) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350227) (lf 8191020978444014092300) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310388927) (lf 999900283352629284) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914654638221) (lf 139647037456470) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 9150566957436944203852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191888) (lf 8781541968785162420236) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 8781695110963702595632) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 139646433132568) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 936830094608564244) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 6125012669280108625942) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695889) (lf 85763786211339) (lf 1695889) (lf 1695889)) (node (lf 4362477615) (lf 1116978477548732444) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 111063023444042) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 7305649331493499338784) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252047977422446610) (lf 981890281211904064) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1548445) (lf 8486511185782886891584) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 7305604284502109274124) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1117012562409111636) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 8559964871516177481748) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375413) (lf 118761215950928) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 1342097980609806346) (lf 136347495727128) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 59928551710789) (lf 134704671178778) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 8191102048734865047574) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 270353) (lf 9060515864) (lf 270353) (lf 270353)) (node (lf 169328146415636) (lf 8486403096093294919738) (lf 169328146415636) (lf 169328146415636)) (node (lf 1728595) (lf 1103509465208782916) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 882806692772347936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194837147) (lf 1117002668079775816) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 981894675970031688) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195679) (lf 7305658327697637818380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 918820090991050776) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 1144037459110920278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 6125057704176870785044) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 8560181070686570725444) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3539313) (lf 614411) (lf 614411)) (node (lf 12685025421) (lf 864776897073512476) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301325) (lf 1103512761596231716) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726385) (lf 972886381230080022) (lf 7315726385) (lf 7315726385))) (node (node (lf 3422724115) (lf 1008892087498440732) (lf 3422724115) (lf 3422724115)) (node (lf 16577454231) (lf 8486484160886587736122) (lf 16577454231) (lf 16577454231)) (node (lf 12618104422856248672326) (lf 1103509466953613406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105589) (lf 7305658340891777351716) (lf 2105589) (lf 2105589))) (node (node (lf 18143888187405) (lf 6711574539) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1008916274405441608) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 8560081960708442816524) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 999900284157935664) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 102261292744728) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 1144037459110953056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 7305703368091958116372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 999917878491463760) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 112155958018072) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035271) (lf 1103466581033435156) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 972886381095862292) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 3506557) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1144000075715477532) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1103490772168654896) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 1044936278955327514) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 1035930175722176523) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 105559827841088) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 828744804203675660) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708850118846) (lf 7674737337554715590692) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6936696433977169445004) (lf 119853479051275) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1035940071327170636) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 8781559983183671934988) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 3288653861) (lf 126450683002904) (lf 3288653861) (lf 3288653861)) (node (lf 12175256455500754599946) (lf 1044916485665652756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973564586) (lf 7305631311597431685142) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302663) (lf 105562176487448) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 9372062967922403770396) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 14497022075) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 105559827677195) (lf 1677910037) (lf 1677910037)) (node (lf 69823350956091) (lf 1116998268758032448) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 8191048000041778364428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 118759605190694) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 136347495727115) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 1117015860944044116) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568226422340206628) (lf 7305604288900155785236) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3506485) (lf 122060287705182) (lf 3506485) (lf 3506485)))) (node (node (node (lf 882795696851353733) (lf 3359079) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550758563) (lf 7379535384781250838556) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162573) (lf 134702523744288) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 8560081966206000955414) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 136347495104523) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 918836585276473402) (lf 12416606359) (lf 12416606359)) (node (lf 5839151123) (lf 118760544362566) (lf 5839151123) (lf 5839151123)) (node (lf 141303956054201) (lf 1044936279357980704) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008776339) (lf 1008918473160097803) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 1117002666804412488) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 828755799320117260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326221) (lf 8560289140584953397286) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 1008892084880637976) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 972867689397911572) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 8191291225207982391364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 103365905563788) (lf 7527172387765978988572) (lf 103365905563788) (lf 103365905563788)) (node (lf 990906280989769868) (lf 101166210834470) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657385143260479536) (lf 1044953870872936470) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 1116994970223149114) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15034163400) (lf 5903624713299868942348) (lf 15034163400) (lf 15034163400)) (node (lf 2007229) (lf 8560036937906308562980) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 136347495596043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 1035937872303915080) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 999900281742016524) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522841) (lf 972885283463266352) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079196) (lf 918839882200645656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 1117019159478976612) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8781442893991406600212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 1117004865827602456) (lf 6778298403) (lf 6778298403)) (node (lf 128107668906181) (lf 1103473178103300116) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355080093896) (lf 8560199058696801173524) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385055) (lf 3408255) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 1116978477548617756) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 118759067967536) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7674737332057157451802) (lf 2023603) (lf 2023603))) (node (node (lf 10000416900) (lf 1144016568389681163) (lf 10000416900) (lf 10000416900)) (node (lf 855787295844155546) (lf 981890277923536960) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867210) (lf 8191029985643268849676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067257) (lf 8560226089090658467876) (lf 17249067257) (lf 17249067257))) (node (node (lf 8117414155484147122316) (lf 1117012563684425818) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 9371981929517390020684) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 6051207677487115059220) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 860199) (lf 119853479051288) (lf 860199) (lf 860199)) (node (lf 13758980291) (lf 1103478675795738646) (lf 13758980291) (lf 13758980291)) (node (lf 893005) (lf 8560009908611962896406) (lf 893005) (lf 893005))) (node (node (lf 1695903) (lf 9060384792) (lf 1695903) (lf 1695903)) (node (lf 3959840787) (lf 864793389747929146) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 134706147819630) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 972868789714862112) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923834398) (lf 918844280784126024) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 52232909938767) (lf 6272613637970259607564) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 7305793449980110340134) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 1117019159478976523) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 139646433263700) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1071978769453793374) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204805) (lf 3244399) (lf 204805) (lf 204805)) (node (lf 12550758563) (lf 837755299309240348) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1103473179177041956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1144045712428351662) (lf 118759605059606) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14026940557) (lf 864776894657298443) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 981886979388637242) (lf 12416508055) (lf 12416508055)) (node (lf 46734814781461) (lf 118761215451216) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 8560172043696106668064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043492070650799079562) (lf 1117004865827602443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 109957874368584) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 7674611223571009454092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 972886382572257322) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 1144000075715018776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512367419458) (lf 9150593986731289870426) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608413863) (lf 7305658332095684329492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 1071975471724216388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719403) (lf 900805694092541980) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1103492970520854566) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 6125039693076896153626) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 864793392096739386) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 7527172407557188288576) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007624) (lf 6493920523659648335884) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 7674638258362913259556) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682651) (lf 119852807929867) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744801) (lf 112155958083660) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490641) (lf 8191210129628363997196) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 972886382974910512) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1008911876090232856) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 134701583917098) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 936849887495585812) (lf 66527500755045) (lf 66527500755045)) (lf 3375437))))) (node (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 3422904355) (lf 918844280247222296) (lf 3422904355) (lf 3422904355)) (node (lf 7047028805) (lf 1103473177566429196) (lf 7047028805) (lf 7047028805)) (node (lf 8121032807) (lf 8560145015501272629268) (lf 8121032807) (lf 8121032807))) (node (node (lf 13758505101) (lf 3187075) (lf 13758505101) (lf 13758505101)) (node (lf 4228243499) (lf 918820092602056732) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1103509463195516966) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 7453250302382673575962) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 102260219002891) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 918839882737614912) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 7453151215494289850380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887647) (lf 891813892295540772) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521223348365) (lf 126450683002891) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 1117004865827684428) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 7674737324360576057356) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 999917876343980080) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 6711574552) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1103486372243030036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16644907208) (lf 999917874464931860) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187975) (lf 9059893259) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 107764488560708) (lf 6510223439) (lf 6510223439)) (node (lf 2040053) (lf 6125057710773940551712) (lf 2040053) (lf 2040053))) (node (node (lf 1252017190694215698) (lf 105562176667712) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12685107357) (lf 8486484164185122619456) (lf 12685107357) (lf 12685107357)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 972874287675736102) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 139646433149012) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667527847972) (lf 1117015860944044056) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1679437) (lf 1103509462121775126) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 6494001593950499291158) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 119852807421963) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 900822185827434554) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1103496271069052996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161192) (lf 7674638256163890004000) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 1008916276754251848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 9150503904843137646664) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664121374) (lf 6272640659568023879692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260681) (lf 972886382303821862) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 837755296490422296) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 1117012562409111638) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 8191075026037589147668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 1044953873557291070) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 11476967565) (lf 864776895999770652) (lf 11476967565) (lf 11476967565)) (node (lf 121509793849485) (lf 134704671260708) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449944113) (lf 972885281718435862) (lf 7449944113) (lf 7449944113))) (node (node (lf 1204243) (lf 85770967367708) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 102261292974138) (lf 12013854871) (lf 12013854871)) (node (lf 52232641470487) (lf 127557845344360) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 8560289137286418513952) (lf 1007675) (lf 1007675))) (node (node (lf 18143888236565) (lf 123154362794068) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 8486484168583169130568) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 828759097855049740) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227925) (lf 891813893100847152) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 102260353220632) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007083520195) (lf 9372063002007264231514) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 828755799856988180) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 1044953874094161990) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1117002666804314136) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 134704671064076) (lf 119310502125765) (lf 119310502125765)) (node (lf 860261) (lf 8191237155624174780436) (lf 860261) (lf 860261))) (node (node (lf 13758603405) (lf 3416479) (lf 13758603405) (lf 13758603405)) (node (lf 7449600047) (lf 85768618541084) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 101166881923120) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 891813891624452122) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5704458261) (lf 981886979388424203) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559963) (lf 105558888316992) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 8559955859918876213260) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204310257855) (lf 1044936279626416164) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506840682637) (lf 139646433148939) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 1008918473428697164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8302034753247350751392) (lf 972888579582279692) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 936853188446388286) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 119852807929880) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 134704671129620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 6125039690877872898070) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302667) (lf 85771235328024) (lf 1302667) (lf 1302667)) (node (lf 532529) (lf 1144000075715608604) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 134704134553680) (lf 6510223433) (lf 6510223433)) (node (lf 8121147479) (lf 7674584212968361459744) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546515) (lf 1008911878707740736) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 7453178237092054122508) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 1144037459715145824) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1144034160575987796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 6051225691885624573972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 999913478834339920) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 139646433263640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 1103509462390210586) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 8560036930209727168534) (lf 17114718439) (lf 17114718439))) (node (node (lf 401425) (lf 9328951320) (lf 401425) (lf 401425)) (node (lf 20669825044) (lf 9150485882748046737466) (lf 20669825044) (lf 20669825044)) (node (lf 5839167571) (lf 1103512763743715396) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 891813892027105312) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102814874558611) (lf 112155823800331) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117039) (lf 1008916274136907848) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 7453232280287582666764) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 999917875672891430) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 85767544340504) (lf 53330676293663) (lf 53330676293663)) (node (lf 109964384813188) (lf 126450683117654) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608643271) (lf 6493992585651732906004) (lf 128108608643271) (lf 128108608643271)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 12684927117) (lf 8486367050803601473564) (lf 12684927117) (lf 12684927117)) (node (lf 121509793800333) (lf 1103475378334548006) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315529777) (lf 8560181045397803286550) (lf 7315529777) (lf 7315529777))) (node (node (lf 5570207763) (lf 1008892084880637963) (lf 5570207763) (lf 5570207763)) (node (lf 855785096216887446) (lf 9150566947541339553850) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12618104422856248672278) (lf 1103512766159634536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105565) (lf 7674593222366639472676) (lf 2105565) (lf 2105565))) (node (node (lf 10477894764999764770828) (lf 9328951380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421881) (lf 8486511190180933402696) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 882806691430170636) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277079) (lf 1044936280431722544) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 1035930175722176536) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035937878814244998) (lf 9150621011627589025888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 7674638249566820237332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293511) (lf 1044953874765250640) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1008918473160097816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 1103469879568367636) (lf 128107668906183) (lf 128107668906183)) (node (lf 991337) (lf 8191246162823429537812) (lf 991337) (lf 991337))) (node (node (lf 385041) (lf 3539325) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 981870486714236956) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1103492971191943216) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7674701303260138422298) (lf 2007219) (lf 2007219))) (node (node (lf 85771907383428) (lf 1116994971229945914) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1035933474257272896) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7010438364923710062604) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708849987774) (lf 972886382169604132) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117288054694580748428) (lf 119856096378970) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294659) (lf 1117004865827799116) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 1044953870201847820) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326241) (lf 936856486981271620) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 319525) (lf 136347495612440) (lf 319525) (lf 319525)) (node (lf 120410416455883) (lf 1103469879702585366) (lf 120410416455883) (lf 120410416455883)) (node (lf 15168258218) (lf 7674566193072293806102) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433735) (lf 109960223064088) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 7527136375461634375738) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 122058139721822) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114800375) (lf 828753601639006240) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 1035933476472012864) (lf 2214797335) (lf 2214797335)) (node (lf 69823350956079) (lf 1144019866924908608) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 136348770959460) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 1144037459110920276) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134550210374361710628) (lf 7674539170375017906196) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522869) (lf 127557845844072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 1400995) (lf 7527109337371195686940) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386436) (lf 101165808181280) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 8781442895090918227990) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 139647037456408) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 9150503897146556252218) (lf 12819308711) (lf 12819308711)) (node (lf 14698569923) (lf 1103509465343000646) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 1071957877122252832) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820755) (lf 112156897542155) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 1144024264971288648) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621479630) (lf 7010528436916257636364) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162383) (lf 936849888971980842) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 85768618082328) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 1144050653250650198) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 8560027921910960783380) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473729) (lf 8560226106682844512324) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 103365502861452) (lf 900805693018800156) (lf 103365502861452) (lf 103365502861452)) (node (lf 990904631520952460) (lf 1103486373450989606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657385143260282928) (lf 1071975468637208598) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013707411) (lf 1116978477548142603) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 1144016568390025274) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16644833497) (lf 6051198665889813790732) (lf 16644833497) (lf 16644833497)) (node (lf 1810621) (lf 828759099465662500) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305586188) (lf 139647037456468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389089) (lf 1117002666804543560) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 1071957875780075532) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 8191237171017337569328) (lf 3162395) (lf 3162395))) (node (node (lf 8265006124671624773776) (lf 105558753935384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1144040757645852772) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 882806691967041556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 303109) (lf 1144026463994478616) (lf 303109) (lf 303109)) (node (lf 128107668971721) (lf 1103475377126588436) (lf 128107668971721) (lf 128107668971721)) (node (lf 16644907238) (lf 972891878654083092) (lf 16644907238) (lf 16644907238))) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 981870487385358364) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1103503966308384816) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7674755346455666966554) (lf 1859795) (lf 1859795))) (node (node (lf 85771907383428) (lf 900825487650652224) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 105559827857472) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867162) (lf 8559964867118130970636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067233) (lf 8560289139485441769508) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414157133615890572) (lf 1144034161180262490) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 9372062994310682837068) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 6124994653782087483412) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 401445) (lf 1117012562409111576) (lf 401445) (lf 401445)) (node (lf 14698520779) (lf 134702523662358) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 828752501456273430) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695919) (lf 5637341195) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 8486367067296275890234) (lf 1532083) (lf 1532083)) (node (lf 123709085524113) (lf 1103496270666399806) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089207) (lf 8191102054232423186464) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 1144019867529101376) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070832476190) (lf 918844280918343752) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451415) (lf 828750301761896460) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 972885282792177702) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 1144040757645852683) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1117019159478976596) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473723) (lf 1071984267011932264) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 11879669925) (lf 8486340029205837201436) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082885) (lf 1103478676735262756) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 999900282413105174) (lf 7449976937) (lf 7449976937))) (node (node (lf 11879587985) (lf 918820090991050763) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 102261292957754) (lf 16577405095) (lf 16577405095)) (node (lf 186922681647172) (lf 1103509466014089296) (lf 186922681647172) (lf 186922681647172)) (node (lf 9187586568371679461560) (lf 7674737335355692335136) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043618172539944263818) (lf 1144026463994478603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 1117002666804428872) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465621381278) (lf 972870987395973132) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293455) (lf 999917875941326890) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 864793387331960856) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106405347394) (lf 1035947767908565082) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526599) (lf 7674593213570546450452) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 8560289157077627813956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731940485) (lf 3449251) (lf 9731940485) (lf 9731940485)) (node (lf 3288719399) (lf 8486403079600620503068) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1103496269055787046) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 828750302701420570) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 900825484228100160) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 972874287541518372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86322065875085) (lf 123154362794070) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 112156897607756) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 7305793435686459179020) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 8560181059691454447664) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 105559827677208) (lf 2885984291) (lf 2885984291)) (node (lf 5436416071) (lf 134701986570288) (lf 5436416071) (lf 5436416071)) (node (lf 7047274597) (lf 118759605043220) (lf 7047274597) (lf 7047274597)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p38136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf428c5c071038646128c4c1b901811e9610482248ebb02a40568560849f1e9412740a38eba028a8c3c0e3092603028c2c0e3230712540605181a1c601f28bfc0c1004e04c28bec297056945ee1b281daa2f301ac87a51778fce1d028bac06d0e6e458a436c86d0fba1f6c1b65123a24607828b9c39b086945c607190d28fef22243fb50d380e60a4406047eb81be07ca3adc0a321a604a23abc0a30eae1d6c44388770e821fac8b7c063000a0f728b6c059052603028b5c405096144060d68069220145a62518560a2cf00dc03e5165815a0ad28b1c47d073645861ff83dea2bf162426447618ec2028a8aec1370251456e3a2880c8f97028c3ae885f0f960cea19fc0a30eba217c3e5833ea24b04dc89251598eae028a8abc303067d21c644788710d1d455620984c8a2a700f42038062a2a30d8c15a514f90be1f2a3cec0a30f3a07828a6c0bb0569452e14a82f08eb3004c05187590e591eae41b87aaa293015c09881c505e1451e079914580ae071c098514386ee0bf23bfc1ad00d21dfa3f1c8770fc5450610582748fe31f3c3f8513f81e604723bfc33b02821f3441b877ea1c7438c051513d870a0bf289dd11306d944e61ba82f8a26f0b5c1c85135818a01e403191338e8a1d3a125c303049544c626985350a0944be29a8beca25b0704895c29506c1448605d91208f4301ac1254247848e1e844405129866a0d9a893c89d0f77223c3dd5125819a06940ed812722471db43c9512181520ad288fc6d705f9447606f82b4a23720443e7875487d7016c249839d07d54466027811ca22f1eac41b8752a22b037c14982b4a22721f43ea46c78d8e4446375887b111e22323d0c86b0f41443e26890b08e7b1cf440d510d8d561b1a885c89d104f223c4135109882a1312883c2af06cd21f643f887c8ebf1d7c05151059046210c4514815911e205284cc2b905951ee684c87b88e071acc29c8702a2070ae416450a98bfa403244cc89b113242a2880c0f121e943fe24b80c0a1e70ae487950fd849a1e9605187590f491e8e44387a2a1f708042e3822a8f3721dc3cd50f98f261d1643b8744a1ef04dc0ed50f58146434c09650f38592422c18350f191361ee2877c0e10b1207e2876c2c9214e1b1a3a6c8890e99403e34786eb201e21ba875c73f0e0543a67ff8848a1cf22243d250e583da0e4a871c757110e1d2a39bc7f101461cdc3b050e18eb6028a86fc0a307be1d6c86ec8770fd5436e1cd84eb07c5436603a90d78922030286ad0d30145434686880a28edb21dc3b650d38eda21dc3ad50d18eba415c0934769910e1da2860c0a321821d023bec85f0ef9433e1108bc8a19b06ac093477991121de23f3c8870fcd1d6644487588e5f050c3bc872f21971d6405150c986f20d82863c78f03b91e76860878e82bf01c40af476f8ede217c3ce50c58ed2221c3a0479f8f221d9644487648e671ccc3cf50c38f3e028c399875e82c701c407d8162a183221c3ab50bf80b20a7c1048232a17b2284434c6750e771cec43450bba0021b1285cc05b073a0fba85bc7010e7f226439f888b91161baa85ac07102c5400e3559002a16702f41b0508ba1161ee2109c213042a1a92858c4e110361b2439ec73d110542be0e9856aa15b021423c50ab827e05c2854c6ab211941ee83d87b8a14f21ec3d7c88f0f5d1ce643e87390faa0d9a852c2a706cd428e26784e0a11f02fc2af456d8dd615b4847888ca1431aec353872505f61b7284fc8410e7a1f641b4509d841e00ca84dc1d70ad5426639f87d0907f15ac267883f212f205c270509583ae0da2849c56721232054847c88f1079423637187028f631ec41b487390fa9422e44d87aca1130b2c825c6eb20961ec2843c4af0acd42163c3881790fe205a412c82511361e0a841c6b70e29420641688430f8141fe409907d9136209283dc89b10f121ce347882910fe21ca40fc89b103d41e63c3907790fe1ec283ac531010a07ac0cd50178d26405a839c529087e11c2431c6e30dfe19cc44c889b10c541c62b384cb90fa21fc41f44c1898202b4265506f8e3a1b6a836c4cf09bd41ae00c802f079541a624f903aa0cf0d1c18d5023874a408a832c325063d418e05480ad0ab11f1644387c4a0c31c8482fc3290df1417605680bd03e5416e02d83eaa0b31fb482bc85f0edd41561f690538b9e17643525051816602e4019504f8c7616ec826c6eb109a412e43f8890841f083410786a4a093016c24c83eaa08f1adc2ab504580b61b6435c83f2a087128c060504181f2136a81fc52d08e940f624a903b837a156281cc6b90dbd40de017811e9063221c418503581e604620fdc52d08f107d60fd80a903e91b8627886e0a0671a9c35b86dca06315fc817c495099140b605d81f6a057037c814c3850569409e25887e7110e2022812c2970cb9408e03a8499088940862be85750df1156e03a839f2041155e2ad80bd0aad408622f84910889407e3758367111a223c3e9501d8d2a406e2989019865a1be280bc32b202b14c437c50138a0640463758825201f226c445500d8d8e16d4805c87b1097223c42550098d461a6c0df81c105e5401e07c8103033112de25b84bf0181401635586e30be617dc2fc864120071b1c380900190f23ffe44d88989ffb1abc3644ffb820605727fcc68105913fde372853509a6140a7fac63d08ad) (ReplayFast.packedGroup 6 0x1abc3058c030d8d4a26372806900da4044943d26d12e14a0e12c8318a50301a4035832706122452287c50f250e23ca287c50f127249e43c4878d10064a0c4cc86e50dd5143e35f806900da4a0448a83470e2e14cc94489990a521444287895b189644d493d528980d201b437290110a0d4a1e034806d0a5614c44b8899912b649b493d9285900620aa940c6e70d7e01a4036806b25020c24197871710de222c299880320fa141c4cc9283a4f614a44ad52818f861baa93fc2b9061549ee036806724f549f688886c8a4f712ac22c470f8e1e0c6a93cc06900ce49de0ea8172a4eb205c26f9273877e26ca938c1cd071d49be43e86c8a4db1344284526b80da12243fa526980de036406052678a52148a932c39d081e416a931c04d012149860278224a4bf1d343f45183837a03848c1505989d6224482c812ca4bb00fc063925924b7221c3b4874aa4b305b403c525785020d9419d52558b4618c23e5c28106ca1f2a929c0c9089e010c03e52518192113c0219044a49f14bc0cf524d807a0fec1ef924ba2ee018a924cf7d248f0fec7ba52459b2a171c6c25243837e03ec0ad45958a2e3fea2c7c5950dde163a8f8c07923e20772920c1b1024d48fe07a81b702f2056a91ec0cb0086114c03e523b82b6057c081851ca473012408e523783720de40fc51a78b56469a91ac4ff0ab148ce24a855ea463177c2f286a4a29b45340f842d585aa0b841d4c3a9074e1a92127c06b050e0c0c127522f8b121302916c29506ea488a915c38b07061be2914c49307d9489e2688502a44b06e4098522381c60ad2910c41107d9487e0b481daa43b12043fa521b80ae0714060521986fe1be290bc037080a114c0319215a26601ea909c6550e25431e3b490c6a4230d841939204a313015c8c4520f81c61312906c37924170a5488e520986f20ad23d1c303050e1ddc3d19207001a1e828cec5892339481e18181ad0281481615f831ea4070dd414a82b4a4030d1406051ff852a07248c250438392410a8fec65d23f7168c31b51f9872e0f728fbc053079546ae0e28057235547d6098802f20b547ce0ee807b23e31d343c851ef87460f3a8f0c4a323c147b624f83f2a0870a8c82151eb893e0fc28f4c1c52201479e87c81dca3cb0e748f1c49f20b5478638891c4a3bf00b408e51dd85720c128edc45300f547666c285c31b25475e0188224a3ab124c82d51d38baa0fca8e8c76f0455473e13786f8a39b0e7482d51cb8dae13e28e4c4eb0259471e3fa90c6a38b0a8c32e51c382ca047a8e0c1c90ab146fe1ce83f2a37b16f41f951bb89420e741f651b9872e0f7a8dbc63b108546d6151870906c146ce1ce8411079d46c640484b0a32741342dc518786c644928c0c8230d1d43363b490cca2eb0e741e751738dd645ae3ed836887470e8c1d086a4a2cf06bc3fa50338e3a40ca39fc73f0dfd4586446915d9082159a8acc0e1098544d6402888ca20303cc09850f3882e0fc2875c3f509e9436e09b90cc85ef012489f42ef85de1a7417b472f80da1cba82ac01d206d41160339180a0071b8c8754ff580b6415244dc48522e9092e035824a912f03448b5489580da45ca449c28b2201224624390da911f019c89a48898d4e4112443c1a5232521fe02d918690ef06948ae487588fe4582435c06722cd218637390f290bf1b8c80146e18d4e1b82285c6e50a15141e37285068a071b94281414180d2050203ec06700f90936035824c828701a40a1414780d2051a03cc06700f110c60368430828b01a40a2442f80da10ba219c06d086501ee033807a90b712ac7fa443580da10d237fc6e30dfd0c1637383048a131b9428445058dca1412185c6e706150c263738308860f1b9c18347018dc61c02382c6e30e09216643f8858904321fc410484d90fe2132421c88f10e91ffe44787fe8f0b223c3c2473190ee1cc23b3c8770ecd1fd644391588e57221c39547dd910e1fd23edc7dd0fb51f0e3ee87c28f6f1f743db478d8fba1e323bac7dd0ee921064218840905b210c41648239086208a40dc8431035201642188048f17210c3c5485590d6216a401c86b10051fce43587f2909f21ac427473591361cd23e7c89b10a916863e785a090731f3c41c48118f9e204241bc83710c120d642f88348f2b217c3ca472d91121cb23f0c8890fc11bae44b86ea911b22543754875911a1baa437c8930dd5211e44886ea8d1f21d4347473590de1a3a2d0c8470b41004e39a80128e631cc4009472d8e5a004a395c72b002546be18181ad050e0cea866c0f1219946a60d191a8a2631b9489847038dc61c0a837c6a720dd41a62bd9068a0731a9c81c503181c240c2222c075088908ce02c82328db31a9c36c43ed80b60fb2048c06f012104c602b81308db71a9c36d46df8d4e1b7a36ec6a70db93fee0388ffa82bb01c40ae415b80e2056a0b0c07102c10fbe02d83ee87e3016c1f85049874a41228d6c71f0df146ae15190fea35301a407581670281469e2d48032a34b11ac26241978d2618da0cac1970dee065281ec57f207914f62c481f4867f14fc29e833ea347061c0248120a34306f42bd81f2a33f15ec0fa43f380b60fca8cec6d709f5466e2bd81bd0abd466682e855ea32f038426247cd906e1f323fdc7cf0ff546563a58777910e1dda8c9c0e90266049a8c8c277231f036c15a518d805e)) (q (ReplayFast.packedGroup 6 0x4ca600b80290449256631e863b12b14c9e3738842a64b0ae484453238a6e1412899c03700c644cc435473d8e7a1382990c16d02ce34c284bd097108d4c7e95a84dea63b1bdc1c9531b8d8a21ec98cc84b10861a0c2da5317853208441195315a2a64c4e8628126a6230a4c987c20904654c362af930b8152131a910c39d24414c2603684870fe94c1e1228f38a60b0a2c0da90e0a6070704980c31502b54bfe3588700a5fb037c97dc1bb01814be606f92f7837a030297ac58909e94bce25083f0a5e3124c26252ef8c76212244cc89910f14bb62688504a5d7014c8f752e9a5b20304038831ea5cf112c2248d02a5cb19d439d8880a497492c1ee510ba2161412971c0e101b23422970c037089601ea96fc501085d05060d580f102814b763ed882ea5b7210444652d980e60a6c06052d78ab6341a96ac0e901e233ca969c10121694b460298224a59f014c01952cd8e3e1c4a2d2c5a50d821a92965c2b30652021c13a52c984fa07fc12652c7891a16fc1ef52bb89324aea86ac1a521aa04aa962d0770fa94b0e1c7818b0df14afe1a082bf06314aa6298808f033d4a6e32186050ce94a4640992719ffe1bfa626c32f24e121262cd85b48f9f1f3c42449bf8b361cd24dec53913531c0c2b589159082228a479c7250df1048607a815a8237048400c811a861b0c343c58067122a23cc0349290861b0c344df86e31899245694d89bd122a26a44d9c52f0e4626663539018922b26cc0368069061a26fc48a8999189241f44adc6e3127318ec4454915936618ec94d89bd0a560cb435386f90e4a24e418689bf0dc601a4035895b122a49ee19a86eb0f860c224adc153253626f4295832d0d4e1be439189a912b601a4033806b257e3a1e12c8d2692b714ac94d89bd0d4e0c344df806900d61be4392895b127206740cf8153039a245419a83090f761f4c157836a92b714ac94d89bd061a26fc034806b0e461c944d48939011e256c31e927b0ffa43c4743815325514afe295817f1d0f0c34034806d00d64afc21f85230a423a1c34f8631053a4b06251865ca57f0c344df86e300da019c4ad84598c7a12ac89a8458a57b037426352bb874a0fb21e9c78d02e90f261e4801d07a54ae6437873b0cf14ade1cf83caa56b206c44652b38a6e15aa94dd29b136618ec18689bf25631b8c42152af902a212c2d9868909bd4ab61df845a8a1714fc28552ab899e205426f52a9922a4a9e19a8308a54b18f493d52a38f7a41dc84c52a184b2419294cc529253149be295926ea52f1e2c4465275907a159a937c1530a3d312e33286fe989314dc2834c0380d201b493684d117fb425c41449878d1a0c2a4b8c6ab0d9122a614d8360900f075c2b8430f895618f422c430d93660c3439089390e3e26a418787c10f1649e447987bf100643c4034806d0c76222c93d86e50dce256c4cc8915087e054c625430f93660c3438f89a9115221ec44188410ffe212c43e871d137a0c3c40389990a6618ec3058567108e49ec252868312b641cc1d885b291530c3438e8bfd1379201e187853300d201b437292970a0d0c3e1878999115221ec40348a9861a1c7c4d48069104e44c44c34807861e2664403830d0e3a26f437886ed0d7e22a43528971122a0d5c38d862b063125c6034806b06161a0436448a980d201ac15b82bf1805201e186871f13521b9439089390de21bbc034806d099a1424414882f105a209c40b878d111a20f493c863d11e6256c047850f12e1200625285668a1f138426f81070762067c23c81cd094a15c2187c30d0e3a26f438f89a90e4224e437788a900ca01b4033830f099a1a7c4c389710d5e143c4ad843f0a4218dc318829d0caa20043c3927911e60534060808508ea363c25d84f290030c3438e926f1379143e186871f135201b403384ab0c7a49d44008458861f0c3438f89a90e4224e4377806d00ce147428f843f12b612ac31e8459100e200c3c6886f24f21b9c624430d8a1e26a418789990a4e0c3294fc69b0a394a7631e888c861f1b941879297905a3136626888ca5270c9437c52878d5e1b24940d11306d149ce0f581e50181312648a815311e50c3e28789a925264a1c4cc830d8a964a5c4ad830f0a3a1a5434d869f0e2e0cbc31e850f135218dc37c830d122a1b9c940430fa52e256c31e89710a1e26a42a592730e2e1c4c197862d061e26f435386f918924a0294ac11102e93126034806b0dce4a54624528180d201b4033888d0dd61e2c40287c308b24a0425288f30b2607340b9430f8c7a0c3c94dc87b17fb185c36286af130d0c3e197806900d61eec421830917fa312448a830f0df149ce31e806d00ce1aa435b89bd0d9221ec3ff927308b54a5e28789a90a964a5c94cc43f0a394a5e21f850f1352152c45480650a421a6c38b81c10e260a8c34a86550df2030418784bd247607ac2c95295861e2452943c06900da4a1a949c06900da149c9438998a52305d408889708a1f3134287528ba1e21e0a944c2590c65313631d89b298070c2c48a450f8ac601a428792891332300c49c928b122a0c9437c86a7137a4a4493c88f302a613dc62652918f0e1e3443e928f8dd619ec364528b8dce01a4035928a980701a40358c03122a4a36373928b91160ae4878830a9807143c94489990d7e01b419183470df21c5c3538697137a419c4d989870a32) (q (ReplayFast.packedGroup 6 0x8dc2dd46cf85f6378c39288b90db61ae436788d127f60164a058f369173378c9ff8569094a02e405a80591192505420e84ab1172505c79b90730ab1505e05c80b5002a008c11b93d10abe08947865415a81222da704c05b07fe10147044de380ae4ffc9bb86d700b20bbc9e880b9016a157c6f18021002a04747f98379002a008c1128ef6a8270ffc2028f92a823497c03d540f804a00541e7540d8c764db2a05c5c31f754dde35d82fb26ed50061ff8fa2a7ff428405b80a7002a008c72188b5056a0894a0082af27fd390e05a80a703f2390aa04c4af1191501e3e99405855e0db2926c3972499500e11089329ddb016c02c8eed047e3c929eac2211d634bbc9aa82c88ad34f542b48eb1016e029ca0082370472500c15a8f82a80702dc00a80232446089477f4eb1a7aa02d405381f90ad2390e00a8023044a392c11b80571c8604dc7584e4b80b2015c72581371d79500602c80150046089446682211de11b3e05c80b50d9d4ffe11b8efea7f3488c7c353d585f615a47da80b9016a4f5438e855ea7ab02e405a86dd0d9f1adc2af4569817202d42b4855f0d9d3fce02b8e4d9c9a04dc09c8da29c9b36fc09a8e329c7708ac3b7812c9b57008400a811c8d9f02d40538dab0d9e371e17d81f88d9f1b3c6d586d700b2015c71d8dc71c9936ae6d593d49d7f04dc7694e3b826e3afa6e3c057047a39e26d5c0b50ad202e42af8ff327f215a405a80b90abe1b3c0538057004200546e382fb03f238ec09c811d1b55371e2b480b50172157c6e386cea7fb043c4b04dc7816a029c0108015026a04dc17d81f9023a371a6f1c05900ae008400a8e4d026a04746f14ff38dae107c7d746cf8ad202e405b80b50d9e4ff42de93ff083e19742af88d70c863fca9ffc6cf0ad202d405c855f0dae4f529fec6cf0dae15a405c80b5014e234430d84c90abe3eba938d27110754fee02d8fa28d9f15a436793f9816e02d402c805705de1aec17a9377057e0d829fbd15d21194fae32186fe8d9f15a446b86cf27d545768ae88a2a7eb0d9c9f9c7db11494fae9f582fb11694fae02c805727d60cbc19a82f9057e22c29f5c05b00b20abc1b387d11ffe423438286b10c8217d446852a9865a4aa29f4c52b02a606629eec1370272369a2b4d3dd0dae15a29f0c0b7014e0ad2773c23d048a3ad275fc0591d7e08f477345698d6e0bec2b4539d86460e42470d103116115be470939c8ad3008400a811d016a029c0fc93e327c24fb42b7856927d2248a2b7c905021e22c22b4c021002a04749f6856912ce15bc41e88450f5e1f6c881823f06d915a608788c927d615a29f8c52b0df14fb602c8dc9047a36ea9f0c021002a047405b80a700b24f849f6892f1192043c15a82af27df37cc11e8dd8a7db4fa40eb88b10ace4fae41e87af2206088446653e9924e22d447e93e7821e4f3c9f2d34121314f8e02c805706ae0afc17c53e1917a259c0eb8922a7bf08f477753dd8d6e41bc27a841f27a24f7277bc239046e3bda9eec0591e6602dc05382b504723da29edc05b046e3c1a9ecc05b04723d9a9ebc015004608929eacfaf27a702e405384c8a7a3016402b834d05dd4f3e08790a2a6671bd4999516f8e8e1fb41ff916ea79b18b431785eca4af069c92b42178d3e1a8c10b53cb857e4f26192831aa77706fc0985195819606bc0b5850123b646549dd53c78a56067a9e2c7e30ff14f0e82883eca78312841f653bf8bba4c3a765cecb04723b029dec39f08894eee075816b02854ee635f871481930a0c06490e0a76f145c85a5015864e40529dac501028d4ece0d580f102594ec60d9875ea75f0eb435253ad814e02941cf805100654eae28c9022a7530a1411553a780a20f429d2c1b102594e8e94086caa7430cb40cd924f01ea42d295fc323257d4e7e9cf89d7021e2a3a9cfc10b0222289a9cec8ab022222f2470c10b021e23828bfc05722fd4e6e02c8233005203029ccc87b109616ca412c82502e54e5e35e8712a72b1ab4362505f8e4e417a9c9c6bb0c421b629c8c68b05994e3e33f868126894e362978592a67b1afc1a6933ca71706ec96c53898c76088416687b30f6a213c40d85b50d1213829c3c3bd255d137634484dd0b714e164328678a70710fc23b5381900a214222ec86f1006117289ac5370a05216e89a885aa6ff0cb40478274a31b00648c651fb80ea01cc8fd537d871a0a9c33a537b9e5a0fec7974867909a219a9bcc6b926ef1c9436d5375908e41dc16453739026207c2775371895219ca9b7c59b201d4db696d856aa6d712e42cb535f80ea01bc015801726bd1a3e34793699036137a9b3c06f004e005c038811d03394d962988474a6c736fc6d9816919fd4d2e293934aa6c321ec3d79098a6bf11dc23a84b9079d4d76165935b8f6e2214364535980de01cc9948272a6af16d49aac84f0f654d26195806f00e24d229a9cdb902d233da1e9c3d30dd54d468259102a69f21ec9a6c7af22054d2e03a80710a9614829a4c52f03da066a9a3c60f0b69239608782cb2682230626884e0915f22bc0858111118122be457810f11c94d16270934385964d063db881ca67f01bc013801700e204740ca533d8e421c5a99dc5cd0d494ce6437873b0ce54cde194933580de005c03980292667089413b486990d221ba998c86f265f213c2d9532d84ea4cae05880a50569) (ReplayFast.packedGroup 6 0x16c1fa87a7288e1fcc3a947a780b600943d394290e611e9e705857f0b0a0fd402d8cc50fe651343d34cc587ea467466947a78766016c02c87a7249208e47a347a78b1250823a9c753080a101c7f147539f9210247e647319f9610147f043b3870a4f82137c40719890096205805b00b209bc7678eb91afe3b14012826b0e61009602d80391a82031401283b30e9e01e2398c2371d590ece02d80571c6a03a4083941907ea1db49208ed9281e48b476d84051dbd009602d8d4100ae38d407480591d7200e405a802102ca34b40ad82ff046e3ab412f8ec300b2016c75c8201050a031403383f5004a00543d087a70f561cc43a9886b088e0ecc1e68eda9aff09bc02d805904723ae268cc63b0dd509be707826f00b6016468c8f4504723dea68cc3f500b601642028d190472503c79e4d1980b6503c7b948ed80b601649ec8f2e84df09bc205805b020e016468c88ed1e5e47c4927826b27b523b61fa840b1cc6361c2048d7f00b6015c4764d879cc6383c205805b00ae39ac6bfc0e9230e4f8268cce63081604e445548ed9cda472c737426f9c1e102c02d83f50de21bd437b88ed0b263bec68c81671b0e10146bf8d2d04de3a3c90c8eec9b0f016c6c38f931d39346620581391a3135fe02d8025002a508c7c985191ba635fa77dc40b027205b468cc32d115523b6707840b027200e4476807702da346477d84af00b2016c7a28f15047209a47bd48ed9c1e4654205810700b647cc0ca8d2d1b0e12bc47651f38dee1bd437891cf04da3bb278ac05b00b23d1411b8f14a3e3383c205813900b650247cf5195816a008419694329df7069406691f09a33102c02d80571cd634642578efa9f2702d4010818328653bee0b6832d11d93bb6a1c805b1dd9383e2058e0f0272041c1fa80b9014e22ac95484c4985716046154eed9dda08dc77d4e638816383e0b2856e9bbb05b46ee4ded80d608043964ddd818e01ea6e9d03f07951d9e3b3877a9953011c8ca4c4182da47ca615c5870df1102e02d80591882102c6d58ddc88173104707805b0816374c2c08587185637e465486f9065a50ea615c58100b636ac7318c2b070e37b2731c05b016e488c6f6c2391bd9374e705840b88161014620805b1b56384a3f9c58927a5102e6208e171c1e0fd402d840b1f92102402d8f9323963f32205c3f50172029c264805b1c2e310402c8f3d047a385c620805b00ae398c70785891db604dc2528f931f9a102c36b87f311a622043654c4180c2374c1fa8e0f1c2e0fec1ff840128a231046d2c4eb1185310605c80a700ae008400a8e59188239946d28e690dae234c26486cb0a5a161c43d87af022e426445883270df151461ff83fb1c2e374c1fa80b9014e015c03088c309d61314732544b8fee10c290cd3e1070f0e1c90c54298dae0fd427c5423816a008485a832702b9507e3db82ce9e2f14046d94e0fa83e0fd40128021002a383c296852f0796047ca114e0f9c1e507c1fa80b9014e130c2348f172847016c70a83fb1c193c5ea0f83f51c1e02e405394290985383e02d80232896508c78b8e0ea847016401183ff2845507ea2883f5283e0feca2983f5281e491e11c9246a8a70164a078f3ea8a3016c02c8f47283e016c11c8f7ca89f1b1485382caa89b1c9c37c83810b21507e6d5944b07ea02dca2683fb283e4f4c82f9222a89b016c70a544b80b638541ff8e1ea8930ffc7d654479f96101c7f3497f89d625faa22c3ff08023fbaa21d43d016e3e6490c9222a8830b3ca1fd3550b7508161fa8204a87b503c664543b8042005408f5439854e08e477653f98e4e02dc1ff8fed0afa4f847c14feda7f23fb2a1bc899221950d601280150a5a0f2aa19c32502b50dfe1bf9222a8631adc36c53e382a60afc18d535b8d7e4f8a6e9cdab1ba53f0e9ad90989eef3f0c9168f76a85f1a041654f17a4c208dc78b4e0f80b601647a34e099fc210247f34dd39ba6016c7078e131c12385e1fa940e9c1f016c6e98e171c1615dc70a4e0b87ea4f4a6e9c3f51c164f4c1ff8e0f27ae374a707c059046e377a705c3f507f60ffc01280151c1e50bc1e78e0aa85f15dca078e0c9c1f503c70742058172029c2624203840a080c39a542d8d8217daa15c7ed21ba415c8708007025150a601080150a62047aa13c7f70f3150962cd85b2a8473d2c93082371e3517d63d782ce8be317d434c85f0a84302d405381f8a83f009400a83cf185150760d28e7ca837396409b8ecc9d030fec7cb4d2d9a5a3a040b58d409a5b05b40b38d2ca833016c02b8e35026a3702a0bc6ab0dfd505621f8630a817023c23c53fb86ee07e29f4c39b085d4f5643d93618f5e0b2245cc22122051b3e9b086ca8d9b02d405381f91fe515a62b493ff11721b5c36683f500b6009400a83cf28251b3636793ff11721b3436b85f900b2015c17a82b727d2186c46693d511a14fa645b86cfa7fe22e436b86cf016a029c010801503f204747f94d9f8f62426245ccd9f117204d409b80b50d9e029c0fc8021002a04749f64d9f816a1b3c05388b903f2016402b8d9f1c7a08f47174d9f80b2015c0108015027204746d6823d1b3d22e62b49409117141be35b906e91731b3c2b484a500b622dc21288c3117a0ec426784df1032213c45c4de3864e4fa245cc05b094a10941d888b5016e029c02c88cd056a183c157863b1e52)))) (q (q (ReplayFast.packedGroup 6 0x4772a4dc6e7264941ee19a910d20f64772a4cc81b10a1429e84c90a72219525e35e85f6a92b06fc07d815ca9271b24a48c87b0f5e20549da548f8d1a1382a46d34109c1522e07084c8a7ab4f543655419868e5062a44c60b0ce9521e43e86caa90b182c9d0548390f61b2aa17c843108e21ec83b942f0d8952062cd85fb0c764cc2a3fd42309c151f608882cea8f74ad427153eb8d624faaa3cd2410cea51de11a85caa8eb0d5417954738d7217b2a38c66f0cc63892a37c111021e27722fac5f510f544d62689134a0ff1344936907f09bd51b6088810f139151ae962836ca2270db488986c4a163133c8585469a0fa20eaa33c01d0449519634886f8a8c70acc13c54198e425062479c6a711e5518605d81f88997132c365545fa4fe422c881489991321b22a2ec6b50e69516e19a8af4935314e419a81d51351516608890a2a8af17dc2f7861b20b5515625c84f10b1942c608890b0937f1ad44df50b18d5e42c2a29c05308f1514625d944d878e11e2a23c2211bad511632192fea88706dc060543d8442183c827543b821e04444ea4e9d8b863a72a1cc33510c150d6371884310f64432a19c2af257150c614882b4a853074c4ff5423a6820b3a4a1c025128550860ea8170a817107ca0554198c5a1c62a07c11103aa3712a05c4130be1502620a93f98bee187a9edc6b70e2d4f6607a811ea7a706dc0fb53bb841608929dbd1270e014ed627093a98d1a0b2a1e9c11107a54e8688886caa73314e474e538d8d5e49f2758c5fb1d614e0e29793a0a2df014c1e8424f835a093a70bc0cd1c2d08162fe82049dcf03448b74ecb9dce3b2a064c06701914c3624a930ca0b306cc82c5157850e455a44dc0d111353e4e31d8f929ddb1294776523781be48da9afc1af27694d1e2949382a3b7032c8ed52fd852a4bf292cc03f24b1142e269850aa42f032c90b424b850e092a44ac485112943ee14490fa911f00dc44752098a56482273cc47d1cf136960e18da4a5df070c71a4ddd807e377296dc5312815493e14b902aa49314b49af524781f64eea920c5fb25dd21ae062886aa0cf0c8c83346e18e461b827bdc7211ef53b0e0e18ec29a671744699522d8e3a50c22cac1c30b29420e38e9082a413054c29051f380d201ac93f51f18946469614e80c0a32b127c93251878956159a863c6e30dca2682862c69d063142ee43e86c49fdb07b49c64f9384424d1a7bdc34d27713dde016801904491d5e3ab80010016492a7b9c63b0b653d1e35085f29e8b1a8c17a4f41a18a018a79ec4a303921c442ae4f1584024ea277dc71f0e2d3be6027811e8c2b1ad435786b317f5180e30686030c2a2fd2776c3ff0ea53b7e5a8811114f93826a228e089dbb186430b8b769db72efc1df8b9a9db317ec306860b16f53b265bb860116e93b1643386749d87040c9db41218386048274ec6ab21761bfa73cc399089210ba734c5d52781399e31382650da230ac37c846909813996081851b2169385e0d58137218e436a6d2c49b0a3215726b4c5a9087a18c26a0c25904e134ce34c86930d3e084c68fc293046531061cb847f08a6010c91e90450e9e049486e83dc91db07cc82f81f0876718fc2d942058d5a166c9cc86c4804b08141d9802500ae0fec70b8e66840b081402b83b311da00941fa83ff08024f4c8e58e708fe714c40cf457d8e96102e3ee8430840b0ecc4768025081615f420085770b120fd402b82050fe606a48e58e788fe7015c3f942058802162402b83f5040a1fce8e58e3c840b10041fd83f500ae08143f991cb1cd11fce02b8d412396347a102c139019a00e42b18c41088e08122bec3f5004a0ecca07805707f60ffc73243b3876623b401283fb07fe100470b857d28523f5a2bec3b307ea1fcc2058135004a0ecc1fa8e9d081604d4012840107f6385c1d980e911da0fd405b80590ac6161c2bb85811ad203346d28f41047234cc2be4da5881604d46d280249d7b05ec0484e9d9d3a13ea756c4d109bd3a766d285689cdf1bfc80086c89cdb0e1c17e47398e721b2a735d2db0ae1398e2bb92349c6b14640ae4e0f98561322705c1a501a61d6a6b4d1cb1db915f60d280e90afa1db43c981dd03c205b41b192231ad134ce2b181a5019a02dc0538d410afa1db43c981e1046e0d8c15a8c93239e3be22bec7a724823dda1d9c3f51c1600941ff83fb0afa3f4ca1a80591e96102c09a88ed1b4a34cc2cb8e0f07663e0a707c05904723d2a699c02504724fe22bece0b081604d40128da51c1e15d42be83fb07ea016471a80251c16102c09a8e631b4a383c1fa83fb287a02dc02c8d41204239ac6998ebd244608e47644d33826a34cc73688b1064e15ba736c0b500420bfc196815a9a67041c0ca88ab02da059c6994e6b865615ba707c3f5004a0feca1e88ed1fb250d4a268e0e9cc7382c1fa802507f650f4205813511da16142bf944d118613ac7074e359e7e510c9234e0f804a0ffc05b80591e9e08e47f64e0b87ea02e405384c9004a0ffc1fd8e171fa5374e1b685711b0f21043ec4d7f8d361a8c17c4d418172029c8d248ed804a0ffc02c88ed1e6608dc9eb8f0891db00941fd83f5017202dc05380591c2e3e646528f2d04723d9491184c90b02417a3d3c1b309d604a2012c7a711da1e9c0128d41016e029c9044d4180ae01641774cc5865e0bba3d3ce17004a) (ReplayFast.packedGroup 6 0x58be0dd8360ac5b091411e8f22ac5706f40cc56298a6211dab13c52b0a3958960fc8194ac47244429c890aac434d3c886561f8dae3e5ab0ec3352889586e02b80b506c20bbab0cc63d0dd5585e041819aa70749cc06080832705585626c851ea57318f495c56138c7a1b1a434c2af10d1584612c92bea4030d0c900560f8a5e417ab06c32d01060acc13a543fa87e0b22b05c1530a4558267b58fad0cd23ee25eac6b117a9581e2c685970a9e49cab02c6c10bdd580e35786c6ac0313442678b1cabeb0efcafa55b1ab62222a882c6b3220a1bfaaffc7f7101557f635c872309e257ee30d86d8a2171acc29f84d322161bfa9b5c72309e24daaafcc6b3216d57de193835b02960c6aafac3bd168d57ce1df83bd1681549e2689526aacf0d64ab38318abe312f425a80c0ab6756cc7fe55ef82a60c6a882d10509dd56ce43d88791106205440f88412b6522663558898ab3b14ccace55eda23612c2af5d28f1086553c2d79482abd31f743a555e78a66190438d5341a682138aaf2d5b10f59578eaae80c0a6af4d5c91655b590a6212c3ed886506ce56d433a55e18d66134c29f910b2119577e40a90a2abbb1c749ed95c70ab1576e04587f2abb3213492055d7827a06629c4c60f271157569aa8f92aba719fc2824e6b895639aaae8c10f291f211c8448817291d573615795ccab9f043ca0f55cd8c1e19d2938d2710ad528be29b8539145d21b62fc81cd10da19e2433c8670cf1572e14e9082ab934b1416555c78e3a420c25193daa3bf006c8ef55c589361562a57c4b3295d4d5e16485f926ad570e25592b8ab8314d42b555bf87520fca22bc4a908ad56f60cc923903354dce2679372aaab0c9caaa50018d92400438055bb8c8214cca0c55b98d7a1c52adbc0e103f202f426355b58c820cbc84155b3a14613bc099856aab6341f428255af9052205c75655ad8a724faaad5c04d033956a61dc931eab4f0b5c18c5581ab02148aad2c02d0062136aad1c53329714d0e0879342ab4302b42af559f910221542e5559d8c821c4aaa9c13d2aa5566e08788c0ab331cac3ef83c2ab2f14cc38b559583ae0db2ac9c5332ac541c683886c8a0234044976528fa51e1edc16486870d0249f2991c4d12645564634382c8ab1f133c98f558d804a22da00fc071003e55eaac5d5730631562607090acab0f04c41775585a26214d493a558389361274a0c45078ace51a428355818936157aabfc3272ada0c6cabec1bb033155ee18d831d00e655caabcc07100e60c72abbc4a3207555d605280af03f24cfaab9c2c5058e00caab8c1f9033555be1a3838eaadb06640ce80d903f14a3e442928eaad7037426455698dca407aab3c29d0e29559631586a48f3f04543cf81dcaac71c841a38716aac314d493a8ff6a7534ea4282555f8a724574a0b555d83d20e42aadd3f50e0154ae1a082bf2a554b96972910caab3128482d5557827a1422aaac1532aa1554e0e68198aaa30afc1ab831aaa670afc1ab8318a63754cc98d554f8dca547aaa6c8430fa60db2a87c539215d4036355900ca9eb1c74a6d536d83a64db2a0cc71d29e94d8619194190e42543a806d10d201a21ec3459360aa9720b4aa4c63f1119551e3c3878d20ee1bac34382caaa8b4d54424554389a6140aa5fc537297d550683b9390aa7f1b042d386a4aa7b14fc29b8bcaaa7708e47995539820e5312889c1d5222554de3508318aa6b01441e655338d024f52a98c2bf06a60c62a97c6a7057e54b635d86a4aa5704c417c5529a0e24432190c2bf064153de15394f6aa4f134c5d25369a6d22142856c531215941fe1df907eaa4b043c2704ff98f6e3fe2a91c3bd09bd548602983ceaa3f134498f551d877e4abaa8dc53f179154660879276aa2f092413b5515877e51eaa89c6910d2617b2a88cd0509d63432a87c34721895386a708850aa1b14e437f548d899e5232854c59b0d5a42a2852c32f2149542e2528e6aaa134d541675507857e541636082f4aa07146c3525501817607c2a7cd4f9111953fe08789caa9fb4b1416754fb80ee05daa7cc81b279d4d0e9a193cea9ef07341b654f58d6e1c4a9c0c45b270216e29d7c3ab275d507ea0f86eaa9e71a5437c54f186460afc1a0831aa9df133427054ed822249daa75c04b012153a60ea9172a9cf214442987b71036538c16654e5854e09c2a49c5fd272949de9c7949286d71e343ed81d5064a419418c813d065e49dc1b58077054e09d2a71c68d09c5538640d84e4a9bf088442454dd8f6a1edc40d86eb0d0a138aa6dc3570d7e1c5a41fc539107d536695a84e4a9af14e49b6516ba2d62292902c15d240943168628716a9ab0afca69c3550631534618c81c102b9533e82685b4a99b023413a5085a10a428aa65c4910991532635c85f6a98f07540e88a42a98b17d436454c38dfe19842b354c18d6614fc8015429a85229b2a5fc539178952f619488f2a97707542578570a9731c749ed494b804a252a48fc025123d52de14d94b583820d82a59c6b5201d361e6c3836ca4eb209c93a527f827a49faa42c63b290952c6017801d0239143e28786caa95f12ec06054ad839a0da2a55c6a70e461be289dd13b0d9152a6087910ea94f0bf463054a5820e04f40ce54a38296066a287c53110f6220c40a88410a1d5286070819aa93f1c84389549d8dce18ec992508ba116)) (q (ReplayFast.packedGroup 6 0x27044b8887b102a1aac6d580b9016a157c0538057113225ec4b088c31b52043c0f98fc309c2059426688e69133009402d805900ae3f947a78e731c4e39bc44c8e45091a0f8407481b1026a1fb482b81289b8f27046d580b9016a157c02b8e9d1312230c6d480b5014e371a74ec8a100ae14e42b48e731c4e04d446949c19b56263405a80a700ae235c6d481f905f63a744e0485b8c7a216a9aec1530d460c6a941c0b500b2008415c952b2c4549be9f9965c8e1f1a7434d815324de0c9c38748e791ce49bc48550f98fb65012806c0d706d9135607484d509dd3afe75f8e5e9f1b0c9c18d4f19885a18c24ddc7bb0b59139e05c80b50d7e157c27388a113763c6436086c300b6016402b8021002a047427b8f4f1ce63f9471381351c8a234278cc6a9131a25dc26795b311ad26e609f913089cf1afc27349aba6c214722d6c2b9060d139e45089bb0d52139c4c685ad2c460ae44d788f9a7fa4d722d6c4e712f614cc4dd86a90d3649bc47388a1016a029c02c8021002a26bc08b81f30216074ca6282371b75139e4d584e7114214e44dd86a91ffa21ec3d7881511f2246c37382b9220621c44bb906d0b5a26e247cc9bb11423ff443d88150a7225ec299869b24de23e478c90a312ed3c660888976935722844dd86bf135614e44d78e9d9ffa21ec40a8e57a79e25da4d5c9bb0d7e26344bd853311421aa434d86c910f61ebc4d789ab24de588c9fe90989357228405a80a700ae008400a89ab11cd39162e38e9c93771afc4dd4d9b819a076c87c8062934f22844d380b9016a157c4b98021002a234c08e84f7021e389a4ddc8a10d7627044d380b9016a157c4b9898900b601646cd8f4f1fca26ec44e8815279e234a4ddc6a90dfe171c36089ba9b371aec27b499f87f63f5a4bdc8a1133e14e429b897a935f235c29c88c29357045c0f981d30216366a4d3c9c10a7226224d1d04d076525fe02d80591e5e13ac79b496780b2015c4a3c6a10d320bd239ac6e705721cd239ec73d0d89244627588769193016c02c80570d8259fc35082f8914323244d182210c7624444d586171142193c80689ae925f0c949414911804a251c464805b00ae005401185690c36268c112860f044239144bf8f189193228405c80b70cba269c4d1859b04423e4c42987b722064d6c48848a1925e00944a388c91356259c4d38605134615a42999419135e00944a38967134e1ac43218859288a0cbc02c805705f60bba42cc59b0c76227444f88a11096216439d947892cf016c02c861b0be123264978e57134e23247bd89ae91931ab436488791ffe21ec3d79445065e3e344649099021e259a7c6c91106463e0694482592a6d24be4978e5780b2016c2d1942c925f24bc15780a7016e0ad44d386051f1a187c157805b00ae15a42999419135e190c7c0897f1cad3e3602d80591f1a3dfc2e38f28ad5317a4b2654558a5a5152773c47f1dcd455e0d69156ad4b04ccb52556f8e4255bab14c08f2c514dae296936aac1714acb054fed8e4e3fb26a0c3251a8149660639258a7b71c749ed56158a565852578c6e315e15a9e07992249ccf106c73352c386564b0a3e5c1a70f955a960d29660a497101401e806290ef04dc77383ff20ae21dc0078003249551aea359098ad470acc15880c0ad1f1c7c293968ead4301448358118a7b71adc38982a327b55a7e835963cad3b1af432d8714ad37044484c56998aa2164ab4bc0e121fd5a568559079a0f24262b09c6012c255a4e1c69691852e4be21a8c351069e0302b47c54b0b2555be191956eab935724b2e4e5d9bfe04d472e54638106518ab46c04d00a20652ab8c07100de55c2b45c06f00ea11dab12c07100de02940579624ad131a6c34e8104ad0f021423a401f864e01c403980af0162484400f56858ef21d0a30ac6ab0c295a0e2f386a4ad0307241b0567f8d8217cab3ec8a9037607040cd567b81565182b3cc19f033603d488c55af8a72458289ad5af22690b8617086a4acef0ae4b3556758386065210fc21f22052bc637286e715e159ce12491dcace306ecb2881f8acdf01c4039831e9fb31bc40cf4fc19fb23f02ab8c0a5015e55c271cc0751c7159b62ae8da503920c6ab35c335060d3f7691985209fb33f6437e8fdcac2b0544b0a56698abe1482b33c291052e18ca8edc04323b559960e090b49f0f3d3c11c8f869c730e7c0194da99c72371409b8da8acc7001c3fa566181d204a271cc135027238e2022c04502290eae1d58444a293452417a4bddaa7a2f1c29c8bdc8f631ec41644bd59ed608e479a46158c2a2f52b2fc29f04650fb624f83ecacbb0cd41b4565b9f6a1bf47dc5659829a147ab2bc6c12c9e1a92b1fc03900c53bdeb1f8ef71dd5595617a965381fe1a92b28c0ab01520d82b27c2c12c9d586e02c80b72c3558fe11f963eac9f0b0c0194f259e4a13ac723564d854208ca800c6ab2001592e7b08fc706063a92737c6ab1cdd58aeb15956ca24f3cd411b8f0a86130cd48469127061159260e28360933f26bc4cf85351319443e08786ad221d591e7b782391e7159160479364ac871a8c17853b7866a4edc1844a3b866a0c12517ca2f147614fc5184a419482590629a8a38ac7f3bdc791563d80a20472b1dc6bb2c6158e629794aaac6f18f4568563581ee03e4352483f821e20fab19c0ad017a07e2b18c2c305e1) (q (ReplayFast.packedGroup 6 0x1af42d196c8ae030ad413945f58c2208842fa910cadff00bc26b926723a21472b7ec32504c60a5418f81c101815b1e30896c6abc70cb4af156fb864a5bec12a958aadf700cc0ac957aa91318eca4456f7adee337ab7cc49d2389402e8059240adef0ffc66b56f58a3240eab79c0d1019e3262b78c49b094618c2433c63b055e219a8ebc05323ae0f3ab77c221209d5bb634582c8add71a9c313504f8c7616ec42987b72b22413aaf1d6a32bc545de8bb8984a2234444a4956e983da1642b73c46507a15b962359262adc718ec2cd9330adc3037c13c56df81a2492ab6ec63b0c7a2e12b6dcb5502222a02520c10f1525117631f845c945f28bc5208a48adb31b0417c56d78b4618cab6ac2212c415a4e99e96911ef555be1a395c72972420c19187212d2655bab69c5a30c9e18cab68c6e7203d5b3e17882f5038a59540984121a4ce048428e561fac3e3f4ab66c6a505c617dab65c64126715b2632785ecad8f088498d56c58c9e3deab61c6e5108d5b062548678ad23128cb4856bf8c9e5062433c8670b75482621f92089e53128c24d92549e031af432785ee9deb3bd411c82371e013bd677a823f1e515af62b281dead77033c13e80a2ad7300c4014802300360c9cac556b7841249828ffd41923fe420a3cfc0e9034a1e7ab5ac5270a5e05729e2c39908624f141e15503aa060c7ab57c259063a0c64350810125de18da73fd6b51cfe5aba431c5fb0c861ac4431569780e60a74b4b56b582da5aba692c16d02ce3492b21c69b2c855ace0d380d50ec1574e24983f08dff14dc7ff907d2ba61bfab58c72106a21c5a6e0c3bb076536ee2c680e10b2136d66da8d049b6336c467c4db59b8205a46da4db19b6205a46dd56af9a7e059c6944e7f82d639fab56c6170c1e18145fa56ab8076018ab42c23305be084ab3fc03700f104a60788128ac47083c93055b381e2050aacbc32b0335523624d8519277951e60e0831524754ff627f93fca7ff388c1ff8e18a7fb126c9de53fb834a04dc6cd53f589fe05729f6c6c30c4d4df620683eaa57b0e6c24283dea50700dc031525b815202f426251d18386056a8e4c06b00d2349a891c1a52392448c09351c9826633fa553caa713b2075c53750e98e46165a86bd56d03720662598c499074a0fca554d445055e4fd2534c53913f327e40eb81d513a127e64fc81d314d129ce5548b31140a074c5394aa9a1ae2aa40e88a48a1af075c0ea89dca1930a5c8b290249fe710fc9334fe58a4e152c28f4fc38d761b6a7a7c60b1e8318ec98d4eb989361112424c64310923ae4425832f10ca4df22a1c54301453b8e221851c9d73511487492409d3b014c71c4e7388c64af2625c83d113a312c2b34e578e4613c436c4e458a023a12721c1b700e2038486b4e2783e607c4296922a9b8f06ec8644da18bba48824e0c03901d6059c06689bb82865a1403149a785a60b7cadf4985890a0e6c1ee497b81d6068c0a1496b81f64bba1b9c37d06e61be248bc1b32391242e92d8ddc91f3037424884630122007422248c9827204dc6d044e793761f4a1c4c2030712245c4c484e7118617e4365887b0f5e4ff484c935b1215139e27383891186245c02b8dab09ee3972273c3891186245c4c4820309ce016402b896b069a0be446482b7130a1ab447c496b85fa245e1c488c30406139c45085690e3a14cc38b93ff1b562584087896b20de245c9f6853303ae4cf4493496b8dae4f443664917816a029c9fd4905a91a4262455c32f2b2d0e261c48533040615a49ad88ab12d6245c7fe887b102a4f3c482496ba6b622ac9f389731ffa269c43d810f0f5e440c110896a9157234c4bd88b08713080c99e8203115622841c481d726b623f49f3892287130e2405380b503f222ac02d8021002a389c1c480a7016a07e46e382031156270402b8e33047a0bf436b8e3c9c4f13ac09a811d1b81371e02d805900ae38bc2758eb893834cf472149a78d5e3f0a455c025040622dc9ad88b1057222ac4bd88d3245a186c46688d1131b0884758497b8dce3ff443d87af102a440c45e938d20da16c446648ab9142080c1c48535118a22ac27b935b11624cf445a871d29720cbc1b487d30f5e42642b7852b133122ae99e88b5114214d446281d5115614ac27b871d13310e2610185690712234c7fe935b10f622c43d7910309ee016411b8f4e92ef0cc41b343898406139c05a80a700ae25dc7da8e73026e3b8c0fc838906ee1c5a4bbc56909ed246e066888700723d0244cc5a32511080e10188990d8613da44ccdab1132230c44c93fd113226242b4897b131a080c05c80b50abe139c2b488a1016a029c48d86d705f6249c0fc81d727d9246e05a80a700b2015c0108ff30d9a0bbc17a81f3250654ac19786a30a56588c28f813d25460c1a44ccdab1132080c27389a7017202d42af88a1014e15a44bd8539123607e449f86cd03ae1b5c9f6810f12ed246e45085690a7202d405382fb1fe607cc295891b0f7a205c72b491b80b2015c17782f5065e1a8c15f851f123604f42d649af88fe434244cc9af1141080e05c80b50abe22846d58203113126be46988e7935e15a244cc0571cba26bc7da42039b5602e405a855f1142016c02c805713821b8c6e386ab12e221e47ff88990a721c0c7f28f4f1ce6389c14584e91c8a03a40d88135024e080c8e848999b8e) (ReplayFast.packedGroup 6 0xdfc3abc23919f90dfe20f80bd0152132405d837f1855176e005840d847a33e2095c4132ba5017e2ee823280175d9405d800b134e04dc0308d1119ea43cc0db81bd04124c3c96a8d0d2d5216f4682891709d6122c3b987f107c1002e0d080bb00164c3c98b8cf721e633ec11f97691a2201ac1448cfd19e233fc09582d724461d5c6848cf52ef603440db92d521a1002e2068d0f0b7a175c2ee85db1a223414246800b19e206e467a80cd249a340c05a80af180a08bcbb482e7025e4b3c67b400b881a343c2eb8d110bba3414246800b1a1a07240de805e825733fc11f8cfd070a0dd402fc75719e9002e68284eb1a2216f40d0812b0ee61fc4bd183e300be002c00790d1051e5e6a206c0a90176091467f8cfd05ba0b5c678840d205233d2879ccf7048608fc687942b19f9269e68589a725ae33d24d3c13719e233fcbb380bd2e9e269c687813719e233fc36b97a71a0a03340d081c51a020a3c0df8cf300d2438486e90f309f20fd420e975507bd5e9e20b84f8a1e716f42e390f31a094b5e4d38d0f25ae33fa4d3c9a719fd5d3ebd38d0a934f08f467c89a72e9d5e9e2468483091234146848d072f4b104c82449a7826e33d467f89a71a155e8e27583e0934f269c96b8d0eaf3f455c67d52d7817a02a405d902b19fa19a4684841f22bd269e05480bb0cce40a467e4757881a343c0668d01017a30143ab8cf7047e33f467f942b1a224b5c68285dd134d50ae05480bb0bae0ad498b832904ed4b5e0d0828f091a4b5c2758d0d038633cc96a806921a14b5ea1590d500d64b460058cfb07c616f498b4757881a343c06680bb04124efc9878d050b7a175c688848d249a4b44681440d819a34040d080b5015e30142068d112f12090c67b8cff04124c44bd182df05a616f42f08d050d4a10043ab8d0d038633cc96a90db262a1dcc82b8d030fe21d1c967806309b2001443a83df1a12121496b5789848a33f2206c40d2f11598e11f8cf6881b03342068cf303863434247979f1a02068405a80af180a090c67b8cff04121d5c98882df05a634142f186a502064b3c6819153262a598c3a057a3817617a49874757819a068420084eb09161d5c140828719fa5e8612f8cfa881b5e7c2068d05091a5e82206c0f12f3e5e8424184891a12341c1d281a1017a4c54681840d20b55e86078806903424342bcfc289050633ec67e825f048633dabcec5e92e595e6eba58d00af2f0a041479796af3309f4144979799fa3444071849722d95e5624d8d0c85d30ffc068847f248e33cc03497930b7a175c1ef8d1121ba0ba4680828f035a4382bc9d3112ed233dabc8c0df23115e3e23e839908615e363168cfaaf17001c09357898cce33f2bc3c0bf01761bec37e8d0d2eea157abc2c29319fa0a84bab4e3b8362002487090f50f3600341154009800e002471d53b384561dbc9d9578386ca1fd43c7875f0f9a0b7492b91af19e20bfc679813721a243dc0739770af030694bc0577faefe33c2b29c0fd2ca55e0667881a72eff0ba4680577d8cca343abbdc47d08fe341c5988d04aef3104c685570d83921c44316970d0ac15dde3f6905702555dd62bb8d0aaee70bfcbb8c16502b55dbe0d382810fe95db6035828721c145c613f828519fa45c467d576b892e1c442bb855eaed308dc67f976785ba33e2967c3a3259d5d96ba78cfeaec703ec0985151a2a20782bb0d24719e55d7e3348cfcaebb0dd467f575ba23a5d661c28cfeaeaf19a46885755872e340aba9c6691a115d463388cfcae9f0b74678574d85ba33faba5c2d719fd5d263338d0eae8f4c5c67d533ba54616b22e9c5d326755d162088e68ae870cb4041819ea6c70fec1ff8fd29cff39fc9b1545ba8b62cd2ba0cb15066a2b7a87bc0cd21ed5cfe19294d2ae7b2c640888a70ae7751bc51656598a56596270dd73b1c36113c684573b88a611246835739821e2862963c397258d5cde25096a90bd200c41f9573581d24342b8cc06b2e315cce27b8cb2a267031489954a78d4e529ab98c049023d5b9e026839f2dcd2d2637e8b48ae5f1a9c17e8c22ae5b12841f9572bae5617042e18cd8ae5732242df8c7aae2f4c5c9888276a2eb01348ba5647801e0f72b16ce4f1e1e08dc79c4e4f847a090c7754e4793b2043c5484d6dac5a591a6a4ce551d96352472382391ad9391e7278d509a9308f41228e4724ba3522b34c24327df08f47534bfd89a22ff4281455d8aba59a40604e55a7de5c5c11c8de49adb35b492e8e549c9f49747274ef58202056a774cee91de95ca631f88429b0f075c6c3856a9fc3100c7f05727803600c41e7513f80a244faa71c11129c64222b92c3352da14d4e30b9352ae4712ac2b8572182224222b8fc1d1111a1e2c0b8571d8a5e46b2b8dc07500e618dab34c0b3015e01d40389668aae31bbc3789570ae330a1c8685717847a09146ec52b5a56a428ab8ad0810a115c0e34e86a10bd9572615c95c88ea717e42008752a6a702c405297032e2a39ee15a93589b5f4d4c6d74d399a7239ec0b58db8a3fb47f431a57158bf24dda774c23d048a090c774571389a61412b88c6e703aa5532b87c2bf2cdd36d60398071057e419269dc16b1a7534b66968db49e8f1a747a3570d8abe149c291570b82d20772b84c0b3015e157ab83c07300e25c12190c07300e20c82b82c32306395c0e30789b6ad93))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2467881ab00d202840738021004e002c3af876121ea1f343f884eb1a1a342cb86883719fa461468482c305e61b5c8b184f91a0e10741744837934e33c42de84331a1e175c6888ff51a0a12340d580a100d21d7c07390f51a1613ac68688371e52193400586fb0cd2157c2bb8d08a33f3fd468289a719e201a40d580e7014243d468584eb1a1a1d7c3e690cb0ef2481c18191af02ca1f2c1b1919f19e95c3614c978519f63424bc391568867340409e8ff51a0a269c0108027001617e4b8682a12e9e11ec23f843301815d3e4d38ff5027a17e4b8682a125ce17842de8cf1035601a468280a101ce00bc00c8021004e002c602875f0ec2028c3e687f120ae245c68684a3018210cc1fe83df0736341cbcf86fb2ef61582b86d6892e0617b434f8104912717a44495565826e33d27fac02f1fea124c2508d091a22342cab283ef082e5df2ab2cff50926342468584a11a220fa467f86652e9d3fd6017905b2ef233e47fa8cfd1a16105cab24ff5805a002c7fa82932e195de611e91bdaec2343a7fac9a719e202840178ff505260a541488cf91a0233ec0d8806b237a43840688d092ef2416a3b7c76f1e293fd64d38cf10142039c0178021004e002c60280c110fe030c06f8d0919ea04dc0d2812721a2415c03480010e8e33cc031810102060fd42048ff51a1d5c36baa8d110bd208ca8dec79b237a3c52ab2c2451a1d4d7e1c290ef1a154b9e01080270016030c06880c1092e34222f5c5e30bd61a92219cd0901c65e22050d2e71a224d7c68284330142039c013800b180a0b0cb8685bd0bae193c3288dc71a1e03fc26c8cf10ac2343448b90590ee6341c3f8862d2f4633ec1fe95651a115c36219827b2d0700b411952e7851e4b9c680535f88665e6c219802f051e5e7468852e7ae9610ca891d05919e1371e2f09682886733e41428cfb0516340489183151b8e0a34688800b08663434388970d09b21582219ccf9050a33ec1468d110c5a341c1458d0122460c5467982ff1b8e00848b88d090142039c280935f0f021fec21a843307364b9cbc5cd0524ca342a891ccf904fe33f4005802704f6371c1458d0100424bf467a80c122e234241428cfb051a34440508097005e301415988a905861c44386864f1a1a03fcb968cf1122234126e3c02119f245c4684828519f609fc67e828b1a020a34688809704f6039c0058c0509463434bc597931b8e0d841618cf506c60dd431585652caa0bb48918cf0af270a34688849d1a0e1284682839b094634341428cfb0516340405080e705fe0c54679850126be1e043fd8434af170a3432a8d10a2e30a34688800b092e45c2ab2d799050a33e2386c70d2ac95dfe0da82d91a015dee26c9656aecf00c4b9683ef2ece3442bb4c1b3036a5dfabb3d77d2ec3105c68553b3851a13ac2e393b2aeab120c24684891a123414683807510fd5d1e14b80c1056a128c99e56b399fa0a841228d0f0bae4c3cb31400f8362034409b97552ec21d043a287e70ed2049c003800f2d663444b9b8d0508fe21d4bb685bd2e8d5d860688c052496340c1d1806307ea0ffc2048d051a1e17741f75755836203440008005000600ec0938cf70ee61db498887f10b7a21d468285e91a225ace241828f21c1493e68081b119e206b4bb04ded801604c2174c0751bda34449278cf51a0a340c1fa84a5084a0ba42de85c719f234cc98b863285d30e5c23f80d1249a0f7c09b87f119fe33c4174924719f20b64679828d1a0201a4b59524f894a002c06f84230af65d640fc4ded9a0a340c2528297084a37b4bad8cf49bdb11fc0688c051bda16f4926813719e2015c8a28019005e03fc2e696569bdb00f41cb847f01a218b48f08cfb1a0201ac0d3828721c2432c3a2924b026e33c4bc9914519f2039c6f642e1858603fc170520b8baa2cc287fc29721fd453e8a781b50352340467a975d2415453e1ff80d1091a0a2403580a30ec2415c3f8914f249e171c67c979319e213acb238916a49f01ac144848d229e03443af87330ec21fc41ff97a319e25e4c87d8cf8a29f03443b087f107fe002c2de97a319e204c44d3d7691eee33da3e4c2890499093e2de824f19f20a4c15a861f05f633fa127c5bd08fe034400585c71a22128c14b902523c21bec68087c921a6030467d80710402093c67947c98516015c67881b119fe493c9f08cf506c604dc19e87c9229e1db4bc580a29127199c688437f8e663c52005c00b19f25d54685837f1a0a002c67c8417047a343a1bfc37f1a12002c67c81a1017a02ec23f889319e207140df81c7037234046798d0d19ea0a2c034856501aa438405187f521ba453c40483ff09625d9c68589a71a225dec2de85c30cba343c37d841d1a06386cbcfc62d2f3d5dee1ef823d072e343c20e8d02934f0dfc68483ff001633e44498cf1037233d406a847f037e33cc03481a1038a340414590e10e8a43744d385c700c600141ef5767801633e4baacd0b047a33fcba7d1cb1a1d50ae1fb91f891270dfc684847f001633e40d0889319ea0354a1584eb1a1a07240e18d0119e64b541458069026e4342a15c37f1a12224c67a92d781aa11fc43b489386fe342423f800b19f206dc0de81bb19e6343468080d109d6224a879c48b1a0a123c2438d111a0e0e947345029847233e22edc41f1a150dfe0058cf90bb6343c6028d0b19fe) (ReplayFast.packedGroup 6 0x14c3e249a788f601640048035007a340c3e2ce391b42341c2428d048f330d943a087990f8a225617f925690ef0fd41fd90f31a0a34342ee91ea8f33002400587410e8e1f143ca91af21ee5dc4679476f826e5d923b0c0df19ea038c3aecd090e5b33fc007c2dd05ae0b7c1698cf1001e3402219c49124a90d3e6878cff1a16107c8e542eb8542175c9cd42e9873a5d12148c4c50a5a1322134c0091bd908a60668cf5019e33f40688d0900164d7c67f4147826233c2096c1a92611028607190fe802300440508cfd00b634142428d0700b233e467f80a708f6301411b8cf704d248648108461098d0046092800b00220a5c8c24125801200a400b802b00ea4d4c6838d0f090a34142ea84152785028602c9028802333f411c96b319f100266028ff51a0a051c679810102060024246848b090a11fc6888d0d1a0e342431486a50e165dd46d24009828e33cc4d38cf10142039c0108027001600246868011025a08a468882e9094603040928d0925c6462c67a8cfd026e382a092c2291a22049467c80091a1a0084013829119ea5a443ab4291825a002468682eb00223fd468289a710ee33c2114c0091a1a04b41758011028e33cc7fa8d05134e33c4010876119fa462c684822910ee33d2114c12d001234343b08cfd0022269c678812519f20bac0508ff51a0a171c4d7412d8022049467c8ff51a0a269c67880a1025a08a468885c71c76340414a8756825b00440928cf91fea34144d38cf101ce02540678cfd052e0a440968d1119f61dc42e3837e845300444d38cf10142039c151829d1a0233ec0d891788023049467c80091a1a3fd4682800b1a16004406880cf05d6342467e80bf0aee0a5c14885591a2233ec2e38f15284e1dba008c9a719e2342c0928cf9001234340a38cf30042009c00881a5036233d4680857b045208e467e92f906f258ca114c57b015602fc8cd903b069e05449e940119fea34144d38cf10142039c0088d1105d2432c868843307b2049467c80e7045201743964433934e33c405080e721a243843cd90dd024a33e47fa8d1f1a090046219812519f20024686814719e63fd468280a10042171c3ae90e121ba1e6c11c822b19fa00448c583df07fe34223aecff51a0a049467c85c70c820024686814719e60084013800b00d601b41868cfb1a0e126c28c80c10eba18bca4b4433886633f43b0c125205110ce0928cf91fea341405082970522344467d85c700d60cf68618f14824b00246868125053233ec03580a1052633f406789a719e20a7c68081b10ec21fec3b7875f0f9a02fc005843319ea0d940d885610df60cf23b7c14719e63fd468284ff0a3222546834433824a0a6467d806b01420a4c67e80cf134e33c414f8d0103621d843fd80bf001234340a38cf31fea3414685857b122e40ec68384ff1129049609284331fea34144d38cf101ce0ffcb4185bd07c21fb482b93a52f35049621980091a1a051c6798ff51a0a269c67880a1005a342c3b78125026e33d42bd89171a0e1e6444d476f934e33c421980091a1a0bac05080e70ede43440d8979a9cc7128c388919a922f126cb7a476f9fea34141ff80091a1a051c679802f001601b40008d0700c6126c28c84450e92156422388110ac612c2219c0091a1a0bac0a38cf3134e33c405080e70042009c0058d092306125467a81a5026e342c2bb85590a32341c03690d085d70084013800b0186034406084951a1100260048cf90ede0a7c4d38cf103663fd468284eb028e33cc08181010142039c602843321ea01ac0368cfb1a0e18bc17586a4886700b4219476f801233e4016876f019e33f4149843388661e662de82328edf34043b78ff51a0a039c4d38cf1036613ac0a38cf30202028487a82e91a220bcc35f86fd131d1dbe7fa8d0501ce269c67889170ee61fc43b6800919f206cc27580a10ede43d4bb692d08edf051c6798103180a033c67e82932d0a16f42194009847233f47fa8d050f3234442e3876f134e33c40d984eb0142039c219800921e91dbe7fa8d05134e33c4073829119f61dbc48b49af9c76340467f837522391e6611c8cfd134e33c40d98ff51a0a13ac05080e7052e4b9c87a82e980d601b467d862d1a0d051e1748cf90eae051c68889a719e206ac0348ff51a0a02840738021004e002c14b92e70f32030406f80e319ea342409b89ae8f33051c68889a719e206ac0348ff51a0a028423d849d0946125c3b08d071a1a34243f8839b09d60ffc1ee4147828e33f40679058828f3ca405f8ff51a0a0ba467c89a719e206ac073800b05220a5467d8d0104020c0c9d990fb20b23434685879901a21de46848e63028d467e8b18d06a0b33fd4682848d134e33c40d580a100d21d843f8875f0e660ba467c85c701ce347c8684f299fea341424682e919f2171c4d38cf1035601a405080e708661d7c3b090d10e661fc468fc22b002201841ef44339fea34144d38cf101ce0084013800b018603440608d09092a124468690591a0d0ba601682e90866033c68f8cfc886710cc7948299053e0a4c67d8d01233e33f2794c2e92d0520de24a85770ab110ce7fa8d050042009c005848d091611fc6888d0d1a120a848c296b285d35d2c4d3813d2d120ba406880cf1a1233f4149922305860bcc1c280cd19e90ba62de8d010866343c2eb8ff51a0a344424689a7027a)) (q (ReplayFast.packedGroup 6 0x11d219ec6e520210bae350869905e10b9e24081b50fe90b7e15192fa8533046c726426981a621fa115c32b0721001624080cb089614040a187810efa1fec3a8842f000a01ea0a3c6ef1fb1049606a921c80233b64764400f809a38e2006c65d093a18da005c0cd122100262758e20800f10e492a40038006001c67c827f050a08dc67e889519f5001e0038cf50006003c052800b2e96340414097970eba33f2003c00f01be33f400182811a0209fcba58cf88007000c0048d05001e02b40038cf9001a120c23e8d111a0e0e9411e91d31a1d00360078d0901c61d5a003c00f000e33dc16f80091a0a12042418d0d1a2217a40924007801e02ac0048d05277e343c1048233000e224c67e400988fe12342458d091a2200446864007801e02ac00580e32eaa3424688847f0bd23412001c00319f25d2c003400384d233c400780c3047208dc67e8cf701c6037c6848cf5026e069414c87f50e82002400190d08013003c06180ad2496018c68183ff2f15001e680800f014e00240068cf9045601ac0368cfb1a0e08440038d031d3a33dc0a382df9a12038c16f4147801201ac67d821100da341c00780a71d3a33dc0a382df847e33f2114c57b122d001e1158007000209a467881b1001e030c1148cfd01c6037c6848cf5080a04dc9898062845308ac0348cf300d633ec003826919e206c40078009001608a49718cf5026e0d9409391250ee205943e687c4845309146878229262d08ae1348cf10362003c06180ab0fea43843c790dd0eda0b7c0a3822b19fa340c122823f1a1e33dc9df930f1a0a16f43cc42df84d233c40d8800f018600240058d0925c6038c67a8cfd21b60d943e58cf32ee643da115c00f014e02940048c05028e33f467f82d305be598c10492ce828f003c06f85e6801b09a46788d010362003c06180ad028e08dc11e823919ee343c67e80e31a120a643fa90e121a21d043cd8003001a492c031822b1a060ffc2de92211a090a6603597a0828f09a4678800f026e33d406f875680bf15dc817400f80be40a402f8147054234440079752852343743cc400f80be003c12285db1a1d003e0a382a11a22017cba48147053233ec14f8d01001e33d467f919d1a15093e2238430828f051c684834f048a017a0a3c05f054e051cba88d0e828f017c0a382298bae5d5a0a3c05f054e002cbaf82330ec24e6a02fccfd0452343c0a382911a12093c67c82930bba017a127c2911a1233f40a3805b00160bac127848308fa3444683829700ea0302127c38705ce33ec142806b052234240688cfd049e0cf21c3ccff19fa480c92742eb85ce33ec100828519fe0a4468480d119fa051c23d849f0942343468882eb2efe06cc67842eb80d61d7c3d587c885cf08dc4d34291881a33f2146c29120be13220a3c229069e051c682824f001634241468d0705d633ec03990d322da33e4219805719e20b9c44d828b0edd0b9e0d281b105cd0bae682824f1a120a3468391630fde1ccc1758f1519f10bae124828d028e08a4687800b1a660bac31c428d9a0a342423f80d1028e002c03a916d19f20e1c2198cfb056a45f414a8d111a02493c146443380164f848694387828e002c03a916d19f2341412783871a225e3423f80d119fe0dd4680924f2eda1e6c78a438788fe034411b8cf719fe0e141ba8cf51a02069c12f8cfb051b5db43cd90fa828f341405f8387056a11ec1278229086633e4bac8cf5019a051c684828d1a22128c24e872d1a1a341c86e806d260a1dbebae8d00851b0a3411b8cf719fe097c1ba8cfb249e453c44d8876828f5d6467a80cd08f602fc05c80b30012002c8c2849122e2343468381a900da438486e8891028d1cb61a7849d233e3422219c6f70452343cb8b85d70e5a10cc684472d817e5d6c2f3c72d19e90e1e05f82b5180a0e1c67f440d84520d3a205c40b0e810b9e4d78d00849f08a4687824f22fa34441738cf90b8e34142de8621045246f2127c2291a1e103412797611a09093e11482e719f20d3c6848d0f08fe093c2f38cfb04be08dc67b45e79a1a0344035828504025d7468081b521f9103611485bd0c42343a173c5bd05260ad41949716845308a42de85e6845308a402c840c84534d4c004800b180a0b9c11e82430bce33e467b8cff22da0a4c10482df05ae11ec1698229259e340c2038b491a0a49343b7902b19e92d266818d011a22127c24c849307d2343438d84731c362d2268fc21304650b9e9a9800b052e030417385e7847a090c67c931119ed0b9e00593530142342424e8d07094234148b187f10e92128c686840901a20a5c11e8cf90bce0b9cba6806319e233fc815956485cf00246028003007a00ec6818cf704124b3c1739122935f0de467a49a799fa225612f8cf690ff0a0c8704877af2a341a3e2c89502b51e6623f83f723711d86688849d1a0e128c686806d01a211ec104821119ee33ec13e97690ebe1eac964405f8ec21284688977d2ece017a3b0c76100164e6a092c00b093e049414987612735049624f8cfd07e600c4b269756801f33fc3cc8cfd05260a1c035876f2f02033402c800b05ba003c6788d09024a4354b8c92d500e2462c43f9510824b038c149800b08f65d548b681251a211e66143806b0ede5e0406680590012002c122823f19fe343c67b82dd2f060824678847b0f32269c03188771a06) (q (ReplayFast.packedGroup 6 0xc9412c8274aeab0444a0f525fa612497c91e51f180e647c28b3c06922cd3bd60e083131de90a360718497051a45f2ba9c0a9017a1322a8dd51b17d95d4629b853516c15d3e1918318aa7f451417c46238c4654faba6cbfb0bf62fe2ba5c7152d221c5a9e3d3c703295d260ca819f0a5659929e3d3c702c51e9602987a4ae8b01ac13e90e0ae77038c2644d5980d6019c6ac54218e420d1c1155297a52e5082a70c3bf29c20eca8b5d16b28895c6634e86a10bdd55165678b7b044222e42ff9544ae1b0cb41928a610dce2ab4b85c63b2d655bfe110860f1e295bd631e888aaddb1afc2a58efaadd310fc92a56e58cae18cab6ac35d2d395aee75385f689cf04f427356b38c1e40a2b57c63b26dd5a260e1815ea10342046245683821e4f92b36c4ab0cf1598e21690fcacab20f43e981d7212a22ac2b5551181965442273c4e706d1584e24e8444abff08c417c55eb80de09caaf2c2a306c1575e31e863b173151c61199317052609caa37d46f2e76042c54a4df5a8e237bc3308df4ab6318ec31e8ad4ab5318ec8145079827e044483c559d8ca64952ac4c13f2bca4262ab2c75d053e3d12aaeca6302222b928d9c053236554fe0088fb6aa3b1f2c0888a22aa23112c23e9044aa1b03640f853e5a7ca2302520d50d02162902a86ca2b0222276a340c3350dc6222c80190f10d0259aaa84c6e7274154061578b3aa99b398471f85af1cb151d6305931aa8c70754b2e5457821621dc3469088a8ab37241228dbc9c7b372409a8e3ca8a31a8485e543f82224c92272c3bd09c92a2654494ed170541e683c90fea87350ac52c810f138d50ae088810b13c9509e31d8a18a82318bc352428b85160a1c7905409843250e29fbc1672cb94fce5de94ed155d4fbe350869d0bde0b8c38a53e989a614fc2764be797ba2f9a95cc1a325714f7e31f951c85bf038416f49c1834627029e9c1c92ed54f0e24597a2a7671acca86443b88765bfa9d2c3252d5d4e46195955c90c718ec43153818c225b529b1c06b2d754d7e1959462a60f08e4983534f890a4fa2985c4492f1d34163498d04a29f1c9c8a74cff8a5a33fa984c47f28554a0e0dc90ee9e03168c7804e73818a4a0a4bdc4911ce518560b3897a80571bec30a401f8056007a97dc72328a93bce38f8ef2a393019c8e44163837e058a97bc0dd2dc94b9ea04862698830fdc62052e3893659b296fc2c32ca94b5637295eaa5a318fc9c052c78d72515a00fc017003d2dae160953e81030204a284b6396b22dac29c8b6287d741241f58474a34b18c431b84a123493af606c8ebc8ec314643b0509d809e427295cc0c72e1504a60d58128a247121c22485651cf257fc44b437b83824b621b8c37106f61be27a2c69b1e891cc69b18730a15f504c7cf4d058d321a8468245fd8b3617f489144cb899642ba226c4d1111a553c416844d0a0549c635696129ba707546e95257854e129433c524f8b36176c2fd94990765492e29c93f6a43b0abc6c35219855e5532903c843095e20f499c959d0acd419e351869b2ac6145c83352038b36167cacc51cb8f261db44434ed98e423b6218bc317299a55ca8dfc4171cd1448e891906ca37b10ac8df8428a373186c9bc4ee19dc21b5c7685199837a466267bc63d19ed46be321885927d5467e359833522524fcc846519d8a5a46b28bcc13f2b6145c608395d6a2b359e413c514f8a5e5ba216fc49705bd448ea4c85b2a1ff04440b850fd8c9e4952090c43f0242136408c805100924d1a87dc6370c6243de14e865c831306241c081f4a1eb01ac87e50f38b12456286dc051079d435606f81f8a1a31f4c89450c3844254247c950bd85e60bd414f8d1ea1573adc09b8e48a0b33c841818f2a9eab190c7aa4ed99db21c5a81dc4ab257140a611085b4a04319e439d87b28b6b21bc375884f0f6e5bb42da4ff5a69e25c27ecc2eb0bdd1c0e19a87029eab42f43824f29883e130278fc1a503b9270609c89c094cf042c0878a669e2b0ae4a1f4e2781be389a779c6bd0a9e19643894ed98e420e3c1c696910e293b260ad81610386147275ac05129620f3a754c0cb006e50448b14ea78752416a723c0ab2a0138ee7238111021628a270dc04d23dd382e2488444889b112422691609bdb121c96f4da1817a4c2a688c19b00920662687c04f00960672686c8470d0616ca685d2972155342607a815c9a0f01240484d0587520fba681c53724e1180e5ee8bf28023180c0084d018a9a596267fc69120bd24461108911059d33f62d5838699f733ec11f82371d6933ee75482391d4d1cde963848d0e6d33e612c832504ed33de255867299eb212c3d793910b6933ce31e943499e333c412193ef19e615949ef4cf3847a3bca678ccf11d663c7c2b28f1c99e333c411b8ec10aca3d52678c2371e99301615f947487670efc1d94b4983a2042ca3549af8d5e22545e249a78cfe19ec84b4917865a0662488d3550b6d225631d96c6912709cc13c86f70c5a11d2448c63d2b5121fe33d93a090ef043484b47cb821e042c54647c980ea126c97b47c5897207ea3cdce5b026a37f23b8c63d0c762e2a3b7c63b17d91d860e195c48ebb1a6c35182f28eaf593431947338d761cb692382f28bcf038c81744e582224f9427245db899e0efc26f44338392157a206c2590c6d0e1e21f8636869f029cac480e11d3a) (ReplayFast.packedGroup 6 0x230a42ec529087e0e1ca3c852085230a44a7a88c28c9b2d54afa8b768523252c27988f50dc625fc2de85a30c9e505467583c90982332c66e848311ce330414792550c9a412442e829119a925fe008861d19cd25ce00a97711dc600ca4b3c5270a961a7c34c851d0c52249a4a5c8f50e3e152ca6d88c2928b1a944a1c015234d24fe00a854b26960b7c49349338c9e2262493c54b259923f62bd941891eb1b943438b59169a4d0c50548e786ae230a470c6050c1e2dd246cc11114e9235eab1869b0a4e26aa469c54b267923463279396919b13d481948c58a961c7c2c848c38dce1a1c4f08ac726862b1245ed09f0ae122de372901284970c540af4041808207fc03c9117049522c6275925e90930054bab8259081a18d4350973f0141080e06f9430813f08bcb02402581c645b2011d6530261005600a802305f6009400a90a10045009601280150406027a2b7c5fb1091027e04f88b687130e5c1e040b59f423cd42e38fb8814f1c9c19590e480b7112428140578aca35d2010d0571dcd00561c4801500ae008c05a80212d6a14bca7888f511b215bc02cc6170d9d015e01180a700b6016402b93d720be1a5c34886931b560be4197837706ea0d3467d8ee90c3e22c4469900511ad22c602c8057119204dc11c8c3a814f008c39380a706521be429793d71161029e02c80570d2e1a4417a4015802a233444a88d2802b230c01193d7002a00840b2811700ae042c05388bd1b3a0e1409b8db8814f0054011802102ca045c02c80a720be08dc60e40a780460ca40b280b5014e016401080152d6a14b40488279070a08dc6d848c3a7ae0594458c92700b258b42fc802300ae008400a93d105de0de41a081171c9a234c45888d70ade429a45ec0591b9a08e46e748a19bb208dc6e740b989e2428205bd4991ee5027e4a18025128a008c053805b00ae008400a811d071224cc72e810f03da468449f4023813e02e488f93d7004608e49f088a08047008c05b80591c963bc488e823f1e4d228602c8eff046e3c9a2b4d6691d6608dc76040b980b202dc05382b527ae3ba2011c8bd2b1a230c19780b911ce008c72b40b98ad2568c4504023813e563445e88c3065e233401185f90dae1b4c30d93e111a218ec157859b0172235c38a86410cea21944258f9291870e24ac688bd11862334011805b00b2015cafe88d1118a4f841578aa91e4a235c11b935b11c24d5492048e78d7622f2462d58d117a13c49f088fd0046563445e95fd11a22aa446b82af119a18ec2a595691189228647388a092770c9c9f1493789fe111245ec2fd013d229e35d8e56903f0cb404782788227206431d85fb0225025604a80628f631c7cadc40b9817202dc37d86430cba3e2a366c63f0b36268a04fc6cd013e22f2089c59b265d027e36689370f62008c49d8389022604441fa805900ae158c46988c30d5e3ff426788850fb6207c2998973013e25fc724409f80c61d1c3ca88a712ce027c0ee894b06d125ce06680cf2275259e03187470e8a1e54982836912c306a40ee481f9ffa22143ed8879103e1abc2b184ef12960da41b381a501a6472c0ee494b80b2015c662493ba4ee1ec446986cd8f62016c02b8021002a24ec08e8e5d1c9a1b342bd95191312043c49fcda31bf213ac700493b8046016402b8021002a24ec08e8e4d039a25841778ffd065e4a0249dc7b112e524de49b8933020e1ec44a59277128524de02b805905de0cbc0e680230f62252c0129287128924ce02b8e4d2b191ec602c80571e8a259ca97961b2066080cac680230d76015c02c82f5056e0bbc19780b7014e0ad449382af0432394409b87b0840713c41c44023816e029c00a8023056a0894101892780b23bda48fc59b2b3d23f602c8f86916b12948394203926622d449b859b040624fca018f9310a61edc881935b11f922d648f88b5127657f41c448b5840624fc45a893700b60164491c5a30c9e525a45ac9270d5a1804362887b102a22d49e789228407080c17e86fb123e02e405b805b00b2015cafe84f1126e19743588643124e3fa473b8f5309d6170c8d78932af1f166c2fd85b284071bec101561783d2585abc6c25d063d56ae02895aaaf170afc9504eeda48603ec0df952a933f3bb44cf8fe2a9bb537416586870d1a51ea9b8c63d26e136be225886a80173eec7d2848b1f4a3b547d8800b1cc1348e6918dae9a87350c0b581691b85350e00181671a855e2692e8ed0af0f1bc40cc57858c76510e09f928c9a7301c4a214d239a7205b40b38d229dbb183c76e4fe187f23f827f3cfdb1fce0fdc7f75777836613acbbb93c29a5f019c0368d2eaf071a94bc0c51509360eaa54ecab5154614fc54e577f827e5782bbec76b0fc20f0a590cb21167614fc594511b88fa112c258911b00f911761df845caef718f4b685157872e437e24690de8f8f06b48ab83030f8e1de40a2577989a62c42bb4d7690ab15a7638f969caeeb1a94bb8c4d92ee15dce2978916aee3135c019576b9f7219a47b557698ac21c7c38a57678cce3da27dfcf6f0cd23efabb2d223017e5ceabb0c63d095619dc32094190a66461abafc597037a163216fc71f1df6164416f858cadc71b94b71446f88de498abaec40d093a4a22badc04b0449507637186e715f538be31f928c9c5b38b40d181ab1c5d38b6a0e8e2caeb316ac12b8632aeaf)))) (q (q (ReplayFast.packedGroup 6 0x1724183863b05222d1c42388170bb62d7a2e4c5c916ee2d4415d885116da53b453e832d011e10fc87e8b5d0022133c28748518576172429486bf09f224fa2e4cb430c7a2ddc14885c88fcb0efc31d92af107a21948c395bb19ed1cf62558fd28c8b0cb40479629033a10b4aab45c9a71a2d721d9c32b0a6223ca15dc5c905760ecc3538329233a0bec46646398522272c08790968b931724300c9bf16a117f60878a0c8b930aec1d9859d0d4e1c74148901b0b922d9453d863b287d1726353871d203626fc5818a7d141a074483c459d85225c2c56542bb860a3b7415d82912b510aee15d8b6516ee3dec3278b75221e283215dc2bb060b2d4444a8b54857b023c13b42bb87660aec15e830716d10af61d982bb0c7613441d982bb057a0a4435f86eb0f860c141838b7b0b4643f43278633085a092445b85330e360cbc8ee430785225212182c5bd0bfa551215ec291290a2b3a15dcb6515962ddc58182bb16ea3b7487e842d09a20af42998503290e20a215ec64f0d7e1c6c19782b9060a1b2a15dcb6515961afc5bb84d11292111c14886010d5a0af439e86c5020e21ec40a882705763ab43228047278a140c2848533027a04fc3898a7d0dde1bc4047819c857b2ddc5658b651292111c148864105771ab4268873d0d8a21ec44087bb102a2154756804705761a2c2cf859d0786480c3f280eb0f560c1c185833104990aee43885c9057a0aec1cb9598860b21ec44287bb0fb60c1c1828367027e0924153937f14f917f6148911087670ecc2fe89ab0c722d0c5a2863b0bf60a448144639934e18f41d985fd135623841df863916ce5e3c428881b0bb62d6231cc63911c318f41d985fd135604f45b2829111164044aa7907d0a6649b4a0c88e114a926ae35b86a72d7e168c76181c325a61a922fec9e100222b24008863d189e18f45b083bf05223314a8f8b6687670ecc4d5871d142243f42fe49a796a218f44d349ab9356278631389e094eb4f7ca4149e1ad92408c87e49ab852200444d580110c7a27846274a118d360eacbc0921293c30ecc31e84cd16c20efc148931e87670ecc2fe85a321fa408c4f045fd8bfa2d0c4dfc63b134d17f631e85fd16a2269e14896b28bfb17f41df863d134e2d9cbc78851103641b45ac49a78bfa18e61df863d2a9d17f65658b652d0628321d9c3b30de61bbc2fe86bd0b46193c87e871520465b322fec291002226ac00883b30c7a313c31e861d00220f241488b61077e3a6c4d383bf0bfa04fc6628638934f52045b3463994fe14bc2608b6f09563f5a1d9c3b3204618e4353871d0d6e560c22283ad0d4a0adc4f089bf16862d142cd863b16822cf426886a705221be41968a75201e04444d349e18d4e1adc352864f29920b8c84149bf8e3a27845a88b530b361a9c37c832d137d278631e829113c22d945b395f314174134bc749e194160efc268863d0e3a1a9c37c832d13c1282e268863d0e3a1a9c14886f9065a3b7c84b46398766408c31c8b471686182c31d8a0b0d5a28445a246398766408c31c8a118c4e5b22384c329072518e61488cc1002218f41488a110c7a2d841df954e87670ecc31c87090e3a2b0a563c62120dd2b1632a941895871a9c14886370df2166419689bf16822b0c59e8b43168a2cfc268863b05721ad49b749bf8c7a26fc5b28b4d16b257cc26789e0937f18f414889bf158e2b145a98b4b2dea0ae4269945c958f13441df89e18522331453f811128f526fe1488acb16a22dd45ae84d1057252ca384c3b30e1118e62d1864f0c7117f61df8acf159a17f45634709852243f431a80110e1226ae5a38b43168a1ab44bfc63b0d8d1c261488cc10c7a187400883c905222d5c50883bf1eb6262474d87111f8a0c0c4bf43b384921c2487e83b30d4e1c7435b9083297218ac29986f90d4a0cb415b89ab16822b0c5a1978514e926ae1488cc10c7a27844df89ab09a20efc662829122f22b32662c291290126fe1488a7914ee29fcb7a84cf137d27864f08a7c94232d545a986ad0d8d25feb718acc876709241d98a11076643f41488cc121fa09244bf43b3a1fa00441d98ac9968e2d0c5a2863b15910ece87e8291076633065b28b4d16ce57cca4043b3a1fa330431e861d00220f241d98b6099830a44b86832d24e229fa1d9d0fd05220ecc627cb5515922d4a1d9c3bf199a262437c87070c62166482683b296c318f45abc01116ee2dd4564c6ad1415295622496ca94170a44363470984920cbc38490fd141628465a08ac32f0a2d0a505c63d14222d945058b4c942318f44f089ab14170efc148888b290243c48ee8acc93c318f4a218aca92ff18f44bf89aba8862b124bfc63d05221344088951500222ddc5ba86ad12fd268e06e84c493133f7c7e885011d3525fe39e8b768e130cbc12482910e121a9c38e86f9065a295453a91dd21e25bd2384c3c90e121a4c31887110c9e004430e8cdb189e33b4666850116ca57cc5a64709865e09244bf870924aa0a444c48b41168e2b0c59e8b451686134415c86ad2d5d2626148863d111643c48ee8acb158a2b2496a8ace92ff0a4437c832d2e1a29f453c863b2719252e12c9537081923d6193935d2c15239e47383151fe5239e21f83870c6a168c8f048c3a532482434f885c85231b8c148868716ae2d849a18a1085230a4446188f511ce4e9247ac8f52aaa) (q (ReplayFast.packedGroup 6 0x284a1adc35b06b22d1a97cd779161d0c665a983188c8b0ec432251f18de209c2767c4d30a7e45e2719ce7f13ad22c67698ed11a7e3b3476788b11c6539f6a5f91f09b63071c0e2871696af10a421583e707a10556192802f003233745ab825102aa030269dd6750ab134966d88d251a7639f22a6c1e70a99495e92b82709d83152c77a8efa82af3b040ab9266a5d35cb48f68712a50f4c5c94352d9810e11d2967c6bf2a7e4cf20f7ccdb03de0ca41c852cd81fe0bca962c04b009e067a957d30f05f14aae760851ca53f03e4b1e528784660a4c1385281a456164a2a6c54d0b251d5e98b8756a4e71b9c5725271954e07440ea8a44a4d30704af25257a9d609d2909c53517e148261499684a40702b405e81f6a4031afc1af85510e2d425e0889096a397149c37c46118c22472a8ffc75d1a3d47c6a8d8bd8a397181c5fb51a7815256828d2d0dd2ed945fe36082f105e608c4097917ea3230a9c87f518ba55622728c2c51d0de61a928c1c35d018144ee9d38424a23f0d4c1aa80c0a22f0e74aac51118abe070c291510f826e396a87fc2712eb609d270dc4711c3611d2872c1c90181436699e84a31ef5435e10c9538927f149c49f50d38a4e165c2c8854d096d3f663608295052e3f6284fd103258a44a216fc71f05bd427631e96c2a09b154425b45498a92110428e5043a48e0be232dc4a31b9d196632d86590181312e29c90a3102a312a32fc5390cbd0b9e14082e68cbf312c32f8842a05b1b8c85b501381e60bd232fc66b0cbe557a737c5391cdd3e061928f80929b0864a8b479f8a622532099c1330f3d404626893412131401629685969fd3110c3184b5b96c614dc29f8b5a9fbf0cb47e8c08f0a62066a7e2c72703da08aa7dcc63b2869191629886449f17194432980c0904b209428442df85be1c4a5a4c2af16913e1e055902c8e371af4327871a9eb702b405e81f0968718f431d8b429ea7052c66d4f458e420de474e4f258b36430a6b8cf251ae2112c2248d6e9ae33e542298d709e4b35cc7d4844f1f2d3b9e14b83909cef1c5cabb871496bf0c9c15f83572bee57bcaee4a8196e2299253dd25725b529e610c8a55820e2362508c8432ca9283e35b82df2831272e21f90fc91b34aa4a7b881e857b0cb415e48d7a32209c243bd24721ad167634f86a32d750c160e0957c85770c142ce82bb068e5c1c17d8e768c9b0444a7f430783a65032182c3050576167432688d7052229541838b5f141e2a0431d84cf10ed235e1a383230e42405434b86912e9e57dcab18715002a07a49c880e3010a42b475a87f28c9b235c27e864d060f0c1c50848d78576167446b88d91dce189c76e84f90236272c0888e2893972a0453c8a7b13961abca544ee78e4240543138edd1dc713e467248d99dc60aec2ce86271dba3b9c1e484f902363f6c71483bf11b13b9e1a3970703da508429781ed0e4213e48a785971ef615440504ee38576167446b8b7716ba2d9435794a91419235e2a588d694cb14bc5324015802a47c269cc0151a713b6600a97749d830054bb842df802a0b7a759c01521393a7600a974a9d3700548d24e77802a55ba1bdc01506f539ae00a8ed8862f005418b47c9802a1f2272ec01521b1003e00a800e9c9700549674e43802a3a72050c015014138e600a97469bb30054b7e4dcf802a578a6d5c0152df5367e00a96568abb00542ae4d75802a5a4a67dc0152d6133ae00a91fe99cf0054b4b4cdd802a562a66dc0152d450d4600a8350999700547214cc5802a5a42660c0151c71313e00a920096e30054af84b6f802a593a5b3c01527052d8600a94ae96b30054ab94b57802a55ea5aac01527152d4e00a90d2969b005497c4b4b802a4b625a3c01525d12d1600a92fc967f00549344afd802a49ca567c01523052b0e00a90428c0300548c545c9802a4612060c015018112de00a84b680670054019459d8c020a442e48b030c7616742e48b0315861c7435382bb0522405457e83bf287917264df8acf0b920aec5b68a7d1dbe075459f878721fe2d0609e83252aa12cfe40b90a316b92cf60ea9404960b508c9e745c9958626fc2e44ac9864a2b222e4c71d0d4e0aec2e4863d252614b45a14b0183a20db2567cac3159e26fc35382bb0e3a40541488b6d168618f444688431082219445a4acf95860aec1939638940f0efc5034acd92864a2239ec63d1cd5193626083c9168e193439e8b7095930964a994ac3937e295253fc54b2531299600a871f2c0d29565bb8a11aa3228324f0d29f124d0aee15d860090a307440858d9e8c7314a4a5e459d911a206c532811121462c0215dc59d0522214431d86eb0f6e0aec31c969b14f118e6148863b0dd61edc267969b0c71214615d859d1dbe24145ae42bb85761c74353901b10a126ae15796d0934f10fc2904949895618f48b048cda4761482428c9bf10a22d4245ac2af2ec121465a1863d0b930a445ae94f914190aee15d82910b9221444668b550c76252499e85330a962dc45af84cf10864c7c41e83b1116a159a4a4c9490c762dc45af829116aa211c40b90a320da041c1d896db25524b6c0e6950a929b005404792a925b658a4721819c929300542a58b050c76253414888430fa61afc4938efb065e0a8c1af95f1295a5a3a470c36704920a9c9bf48cd860e1722428c5c905222144a428b5490a3) (ReplayFast.packedGroup 6 0x45e4b768dd912b252bc363867f0d5e26bc5738d0b153525664ac95e49bb336d495f81ef002933d612c93a521891ec632787b099e72974a488ade814f185c44a80a692ff1b9ca4240a7814e575c4bf854927e525fea848af6814f1aac371897f014e1aac3718cf519e650d45c286ab0a7239bc330907099eb55e493e45499a8233e49af806f01123d4c627975d0d42250c0a792a0814f3764053863b280650dc886887b2702088467a89e2814f585c886887d2c1e4d7c34a80a705621524a1a93c50c7a53d6a8c8b7e8a934d24297854929e9029e053960e9bb3585c9a4960f0d2e1a4c6ec56179f72585ab18c40d2eba1112b0dd4ed16fd585e6798a8729222dfab02d69b16fd50de9c08ad09bb34d7c6a08cf92eba37647a94fed8d96220c42097229ea709644a597051f0212747a940a78d86029c7e2832f05ae50dcb0285331fda189ab03c25925125cfc7c59482a8830444a204cf5821e33d2b02cc69046e321ab00c2a3072157d603880750a414dc619593f0a5573304955514fa0c60052821c2bf20860c6a88dd14f250d3c66065911a88af4dc422b86411e3157ce17e8fb6aa3b54744e950b3817e42caa28c69f28a157c60dc82eeabdf58c48a282ee845b08b4a4155e58e4e0d347bd90d922f207bcabd4e6b869a1afc735441b883a106aa48c111271e52443624f6b8c7a59b2785cf0b047e3daaaf1c6e714b5577621f94150a52103487d84a3017a2332aecc6f704f142ee33d90baa29f4c5c11688d69fdb453c20f8fecab4f4c5cad34f27847a3c9aa50c083294156ee2e992312b71560635f9580ab731d4c21282baa73702bc05280b101664e6c77455a996c211e273dc943014a39eaad1c0a5016239eaad0cb610851567e039806f014a02c4b80559996e240fc59f9004ab1b0d7c8c1558b8aee2dc41ae8efaab030d7c09782f896c72d8c15d557d89ee10a264eca8709962862641cc9d0472320aabdc6570caa0302ab7c60517dd47063078bba8d7b1af432788d10e2a55bc8e055798c7a2e3aabbc63d0c762c22ab9c60f15e955be24d90fc8e0f10fc2948ff30a421a7c38394148d9b0efc366556997d62ab40ea8b349c1712e470545b38c1a16caaafc6bd0b462344bc190fcaaaf1b9437389e8a07f2dc481f5545a75e11daa9cd5d9108d54de3a982baaa3f516c5fc551797a2428c5dd55158d7e0bcc8a28716aa1706ec38b4719acca42d40e18718a9ff18cc31a85a9088938c60af81c103861c5a464c8c91b7a04d47184d9d826e36727f4cfdb00e6250c7f48032a7bf185c9d045cb8b36172a9aed3df08e129fe20f841d20e521762a5896714fe21749ae54f78c7e1baa45ec1d7117953d668080c0a9d702340194a079412281c506441b8836165a7e5c5ab1f9553668d388cca997330481f5051a99611da7e5c9431f9601cc7ed4fe782a614ac26b84430a453826b19919a89bb21bca6c931f109e137227ec4fd1c113f8605580ad0cb93f2e4a1862b0162414239fc6e30e7d2ebe37186e5175d0ff67f38fe11fa60ff47e543e5874a0f9487d46118c225d32a70c63d0c762e5aa63c7230db9509e31e9426a97f49c450054b38dca1b9c57754af8dca1b9c575512fa25e2f8a85bc643216d41462d48fdb20a21972a56c43d0c6d52a624d86349cc3560428f4be79daa04dc7304bdd8dce2bda301cbdd0c062f9c29a8bd6a37746ec7044e3d846e3d2a6d6ce3d027204dc6d64eff805e0f3a692ceff080a101c7f74d239a4608dc6925497a17e4c441c64fa7a92e17042e18fa6a92f3cbc2df8f3aa89351247d054879e5e0ffc7995483801a18caa3dcfdb204a00342d490509fb718cc31a807512853bfe7ed84091fa53bc6778823704723bfa778cf27047e3bc2a3cc3c91d013d261fd8f488f3b031c3ce546d9ece0fec7b245d98bb23a9aa2ec0ab017607ca5b9c4932e752d8e82d873096b72d6c5b1975116e5504e01c80370005267e06681e08ea71d4c4cf50af97a22f8429f8bf89d0342bca098e80a88747ac9799418a80350047d7543f81c2131aa1ec539235d40de028903721b516ce437884f077a16cc344931ea86317ec2cd94e0927f1afc49f5429aebe5432a11c3572dd9508635f8926a7ef59dc9fb9098a80718fca1a4d0d8d8a21ec43e884b1a194cb6039806f2659231629388c4a7d31a242714ead91823ab49f1c1070c894f86039806f04ed4f5e1d893d6a7bf2cc421152f9ac024be29ebc21914f54f46196808f0a1d4f1650c909d14794e5e954938d903e080c15e538ba13a2baa9c1d39f1b7d4dbe73081351c05299ea368a6713ed4d7634d8efaa6b74b6c660964494f729ec40f53559c8e2cfa760cec1298e50a45954155804e05522a6c5270a993f661498fd8a6a30ca4b0b53418d664fa28d7c6b1235d4bf6062967e968f035497e45a78d3a2d1a04fc5a7013d092e0e0824aa65f18ecbc7494b864a252a900c3a1208110ee294843a96f30aec5bc51798e3e4802697c0691a5d062e0c5811a9a171b9c8bc473385f61cca1a7c6e71a150c5e042834e824314a4090431186220c5a6ecc06f1bb1216630788589883032c62051af8c1e46ba754c44b1d514c16069976e824b06a40924005835e001297ec1a92d7936ae373935086430c846d54cddaaf23372760ca6d13ae075c552459d8d3616725a3c6a31d823f92509c3bd0776))) (q (ReplayFast.packedGroup 6 0x112444b56b186264b4ab57c7dd1cf1591e3b487e709d6122cb2387a69d7700f403196df019a3aeaad2d5a5041d44be73e912ead4706ec0de94b8a8c358cc7f094610cb95a661d492e8ad2f27e45185693a972420c2a8957a9ebb094c13b4f599eba0fec7ac5165817e4592b0dc19f2c360672b48d0d50176447277fc0191dfd5a0e9d78444acff58cca454e37852a420a464c8c9048a36b26a1cdc3026a38da696cd4307fe34b2b3bc0c1231206ec3ae54c78d76531ab3ace9107fe3a3ab36c48f091a3e8a809d1cd1f41045e82a811716de404ab34d1eb25e61c4ab2bc1391da5594e24b9418ac9f1afc1a695ef2679585e3388fb29cc314ac730485d8d36217298ec6ef2639580e797848b1e6d5596a3786431c754c86454912b04e90a165fc951f2efe2bd2100c201050a43d28acc277040609e2741c32d22b136de29989489a87350c7418d43264236daa94d65f2c9a420a849c6170c05230629b909311814e66371960327321984a9452b3ac2e4acaa1ad5652869586e0db90d4ac2f4244460560d8d4e5832966d2cd0d494eb69d692daac1b1c7480d55f78d761c8c36d4e6b865639aaafac539122b159c48a93eaabe31b8c3728be2abd708243ab4a9983a22a62396c2bf0e5a0c6aacec7252b3a0e3aaf2d5e50465578eaf18aaeabcb569468f55e382222ef2aedd16f084951eeb33947aab8317fc5fd5469977e04445585331a26251a4ae05135a5b659141d8842d2269342e2998d0aa63f4c7c3449330abaf021c07255af865239aa626c5390d661b8ca6b8c4d200542fe8a490bf261e0bcc05d8130a0a3414426049478ba2251a8ffc6bb0d4e47fc177559dabe2559aa8ac02d05825452acbd10110ed562e09f85ac8e6728ac5da81d315250d0615f83410e6653c2ac3c02b2119560686c85592679559eb1d9586aac7491c730443d87ca10f41d745b38b660ef405b485d8d3e1a8cb67408581562174042843f207d16ce31d85b2a4e71b8c93955418dc656ba8c5d18b2765548e15f892eaa131ad43219508a6d341241f5847689bb1374341868526d216e205bc6830d0a0a44a91860d016d542629c873ea9e72e7c1df8bc2a99f4a64a0a83871fe6469c0e18014a0e7154c06044b3887e41cc25990fb0d3e3fcc94c81c3246552b67c58632a8cf095c473545380e601bc13a425584aa5ae2a27d1790d7e562aa26cf771df150deb6b86370ca20eaaa1ac3610eb942de37190b6a85f01ccaf554238de255b29e2c3cf21b6576a9dcc5310116514a9d6c08f065a14c4954939503354e6e298808b28994b660a7831e88f3023c1968531271a0af440f92a90336094c12b922301ea0ad49b293ad08f1405e0a78fda8e0f14c4193870729e64b62383c1530e0d239e295961511cd17be2fb84170bdd196e4239541299d0f961f383e48b9314c499b832b0e42519483086970cb6405c80e808f2552565c07a939b0b920e429cdd665282a1c4494c465b8e420cac1a395f72ace558c32d8714a72b03d4b1e45c9a8ca1c5c38a81c3052e172485a851908e93d4e7a99756a6bf107420f92da981f223c60752d9887e582a967c0f32b7945c60189466989f5834627500ba13245c42d64d8ba0164e526a8c13f264516de1d885b68b8f35442e38d8a86b70c9412c8cf9011a021c6ec806f16b23374a69835b2af610e431a52bf84324a028c1c63b108d10ee04683ce82af168c29488c31fda10fc21d959d24aa0e1c12b803302ae3e2c5b092d8a2ff1b94af14cf38a5a492482f86970d2633ca858c25101813fb604683c7268d3ee63208898918710fc206894b0d3e230a679c259125e5d749658c4e95131b8c8db4a8799e62a24b0d8a8699e7029c5448cf30c2e18f48bf87d51fda1abc36386e7230642c47dc8bb0a30742ec52e517f8c2e45fa7f6ca89153653b45d04cf39512460c30b863d0faa4b3c95f86af0d8e1b9c7f68cf3217652ba679c6171512508c67952bf8c2e4afa967c617286a2a6c55786af0d8e1b943738a9f2846297295fd125249704445d051838c2e029c544917f94da524458a4bdd8dc62f7285dc2bf25013fb6a1a917f17792df638f8b7c9f7307547f64b7da2f21afcabd87132772153c8c144e3877e138a3eac7d30faa42ec4214a89a4963ee45448ac92496185c31d92bf224a044456886e70d8e1abc5be52bfaa12295a940c92f214a35027dcc6171f7149c62d18d9ea49718fcb634d0d89fe408a33ecd0d0cfa19ec9984a139432289c1dc8a0c940f284c503517f82224496a17867b0d0e513a582c10f160941c638f969882af00640ab479f865a1e7a737c2c32b011536393854c9bb316a4a56465f8d66197a6bac2c322fd33de39392808adf18ec2b741ef814a07ba39bc3f90e6d0c5e298831682af02bc0ab4c9d86c649c24d7c34d259d25ce373948091cf57d44b948c391ce230a4acc63b2dfd21fe359924a862301c418840a7814e5b140538f7b12b20a5c86c861710fe0cac361861f135e35d40f18b3f00e609da4d7cf7b052e1c841a690d9267a05941b1933f1b9e57940e181c709ee39d47528ee501e244924acc0a71ef6193c053861710fe0d3439093911ef608ac0f186c30c3e4e6cabd487f912a029c7bd864112b258444d7887f0d8a1b1c44086e70e762bcc67b8ad4935f4cf429995790c7a32724acd33d0a6643647bd834d0e42) (q (ReplayFast.packedGroup 6 0x4994796448f8192101479944318192521a1cace4b219503260618c7301c603740708f231a963adc033803701923cec2478395047e018c77583f524a24c1c5ea84311e5e4dec7e88e670e9a3c84bb0827d1e621214865443181923cec0718f2301ba352c2478395260e00dc061806307ea1d5a1cac0c91e7603746a580c30e821d0c3ee874d12d60fd47948f371efa4df479684071e72175473492bb072a3cc4227848708613df61fa80371efa4dea794cf35006e15dc9298f2f08023ce4794844700f9494e79a83f5232a3cb43ab84071e71494676d8f3492d725ac79a4e3582ca05a474280f51c69487e3168f2092d7032479d80e11d6e03746a58edb243e376c4b5841324a63cc49288f370aee0aec8d3525381ba352c0708eb701923cec76d921f1bb65e944b5525181c23adc0648f3b1db6030c0718f2301ba352c247921f1bb61d1c3ca8741015204b4140827d1e563c8492881db02ca05a474280f52601494607182ad1e45487e3a1874d24b13b6e0d481a71e6e4f4c795496b9e5e1d1c3ca848f01923cec0708eb701ba352c0718f23018602a44b584852c063cc42bb93d30ec23cac7428365243d25ae3a08067260a3cac9e98f372c8e4404724448f81c2122675b80a924fd032606e8d4b006e038475b80c31db6032479b848926f6123c0318837a15604e48a38dda891f1224797848d01923cdc0718f23050603746a5806701c23adc061874112d61fd40d18e8489133cd40648f371db63cb40718f2301ba352c05680a90826416c41b9049072a13fc7988489089e10bc3fd875524a503260708eb7035203746a5848f01c63c8c1418f351db63cb40648745048a3ce420f80a928124dec82492511e61502675b93d59ce649fe8558ff382723fca4b5c7430e9a1d0476d8f2d01c63c8c14180dd1a9600dc03380e11d6e030c93f87f5034a392403e844f1e6225ac0b292fca74b0c54790527f815202ac052848d09123cbc79893ab0a322dc48314edb9e6a4df4797848d01c63c8c14180dd1a96019c06184191db6432c3a68fd0a36342ac7f9d1011bb53f4601b8f7d80fa111c1e44edb81c23adc725c1a3034a37967428dd7a48e3922619cddd1bb5289651281d5139d2fee61986f897df1afca9f94b88c03023c9a38bef087e5054bac86350d3e1a84349869904a63fcc3008e4b04f117262e49061266e07a40f186932af6505252ac19d049249fa367c2b90d961b3c9ea8a5511090c2e84c87ad21e20ae419682bd103e0924153830b28d604f40e68fd097eb1b5c7be4bef82a213647f94a77abaa0b22504c32d04f209c404494668c9b1934504810b14ed2efe6eb82371bc92a9e55394be97372d2c00a976896f74c148d846018a625914300851c96731afc3524af9820254b2558d3a515622efcbbc8af917ea2ce431d94692a8e53741d883bd1db62dec3e2807702ea04f4bc54b3997ea2fbca048bfb294a2ce45cd54a5a8122fec37193a515622efc31f8847102e221aa04d77915922be29a2c32f17cb04f49e54b39977e4e94558977915f25dc459c825911862f9415f836b254220bcbbe46858d0a1a1c9a24cdd865e33729d2d77915f25dd43728be525c7054cbc54f3d9e7a4b8c31a52cb855e407a4a5c6e70c7a5bd48b986eb21e207344a54a5584321f6c52a456d865e1c5c38a85330c8215b41b2867691c31bbc19680832dc25d0a273c4e7020e42643d687af21e21f4c47091dc89cf14c4047832d255206740e684e6a2530cb4138500b839a402a2d6c335011e44a43e987af0f764264a5285aca253597489481cd054e3f4440f813d2811252e3db900a86230ca449782591f02252c9d28dd90d3a0c74965849d19f640941885361865209647c0894b274a4d8424e8fe1204a495abc1cb6127364d6abbfcb612c89539e0e992b2859b0b34a7387b50b724fa640d93e8aefb04f499157798dce5dd6b858bf4aee32fd4b088af92edf18ec1108daaa7531ebc41393a8aec3117c1e4575f819a471aba7d1fb1f1546ee391858d0a5a163c0e690a10d761b643ab83c90e620a445a1921905225c2c5814d25a37634929f1c5d705424c3a9d9c4f1141d3ff62688ffd10f6205441390a327c641b28aec53922ba4ecaaf4ca1f0956292275cc5191d71524e1cc844f1bda57a403d50e5892a4392082c69f0d42041248fc6ad123e524aba6c4ff0aad188e2798622aa4b02842518592a5172e6c9f58b9e9ff34a2c94a46c78dd63fe4363508ba116426241fc1d7107d0b2e3d78815059549be937870285970b2c3469524ab4f0afcad39042ae970cbca914b5d85225c2c5ae5631a2e258c2ba3c221213d5cb63458f92ae030ffcb6d56ff8fb61edc3e193f6adfb0c9412c9204adf71aec17e4c258dc651bc61256dba826018ab67c539233d390e352820f0202390ab66c1372dbd5a16150968505a6371ab65c06d090a4382b60c74f21ba1e642de861e993b183c7604aa7954e32740e98b2ca25f01bc03a84749cfb44bc73e8bd2aa7318eca9c4cf5864a1c841a38f5319e9538e95086a10819427e157909ea3172294381489f839a5972448c4cf1121221e1df94e289db133c35885392766462c882889d113e228c40a88211082428c276856b008e221c1ec977cad7b1864b6056bba092574c85c8470a04f114c81387988eaf1754979422da62e08b43ab56b988fa) (ReplayFast.packedGroup 6 0x2a40b485d31d0a3cc4080815d09fe39e2620c165091e3cb40648f330912485c0418d4a9867069c0d288379e5620d61728e48891f123c79a45d382da174a419c9c11d09123e3e78eb7232a3cbc24780db009a027477b820d841a0892244c4890f9f02b43e78f2d1e6a466c2bd84f709ea107483747cf815a02ac0548b3f1a9610c40648f3308a644cc3e78e85015202ac0568b3f1a96032479980a5169a3c8c04e86a10d3a31cc0118e491e6a06ac3348f3b1cc63cac14080c91e6619a479d809d0d3a02a43508c730046392401b8c412a223cbc7988b310baa4c1a3e7c0a9015602b459f8d4b01923ccc229886b0e963cd43ee857b20c61d843d5c4ff1cf23cc2385c4311ce6352c06d8d6c8c9347b42ea842a8bb311f479845d39c6a376a04ec09d1e690f866848e84813b17646a583e11e5e027421880ad015602942478eb7169a3c8c2e986491dee1eac3858f2c8f57086405280ad01563adc5a68f2301923ccc32485f9006e10c41cb886b0e9e43743f193090f320f0c33486b50b961f3c920470b883a0aec8cd45d3813a176405280ad01560f84797848f1d6e2d3479184470bb2352c0648f33013a112c7989781015631cc33886691e723cec314862d0ba61a94385800c891f352c01b80c91e6611fc21880c3039a399c072853b0e9e1dec3c987f9101a0a9c7398741247a3cb424784b12572111c22585e59d0a5234798448f80ce0324799847f0186158c83184ff091e112c22a8f310a323a140b481a303b605143fa83312da1123e06180a91bba01ec9a7848e8bb30f8404e80db01b23c8c29d85d91e5a091479c841d010e0f222ecc0d91d6e036c79180c91e663cbc23f8431018600f492680630b7a1d043a287dd0cd23cec8f08f2b034e5db49858e691e4114ee41b8eb687c302740648f33015a31cc1f08f390a76352c06d859d8ce23c8a29dcc73015a02741f08f39232a3cb40648f3308a614ec79180df0bb2199479d859d2b7e1c2c812459d9e5a0324799845300ee027421880c318e648c42f2859d1e6211f42588563234e1c4417845d99d6e203440587450e9a46c4619459d8a2a5e040fd90628a7702740648f3318e602b429d83e1882e17648f5409d81923ccc0568c731e6e02742b28eb71e6a037c79183e11e5e192420b875707e21674829464981923ccc29dc6711e710f860648f331e6e12ac05480ab015a032479985651d6e2cfc6a5803701be3c8c79a84810862030c435874f21ba4c1c15590450a764c241f08f2d0b7a1074310409d9e6e027479788351a9620cc75b86491e323cc2324c64901923ccc240843101861eac258880b0e9a21aa3d5c0df1e46019c0648f330902030c054844708a618b47968f2104fa3df487387ab21964ec40d78e492ec63a127bec39f259245bc7754f29ad4e3922419c06701923ccc24080c3035220cc73390e09cd318b479848338352192432080c91e66120421880c3015a31d4733880d106612c4223844b08aa114c7988f2d277a18b427f828b0a8e57e42a24e67839a10c40548e689c9758f4796464981923ccc240843101861924798839b089612c4a25880a8c933cec7258f2301be19247334e698e8a4f52324ce4b1e46037c75b81a901923ccc2408431018602b43238649204e3cb4734880d106612c42a3844709fe4ef2734c431015243743a293c31ce63fcc7244e679d6e019c0648f33086202a409287412811392e06486691e6520d604e8f2f1e6e032479980db1e4620d472586691e75392e79880c91e663cdc7338e4b1e59399eb5c880b0fee4c2a725cf3101b23adc0d480db1e46032479984311c963c8413e889b0b7a19c47f08f391e6a107415d4e4b81b62ce61338ef690eb18b479d483581b23adc0d480db1e46032479984810862030c72584b10ce219a42238f391e7618b4790974510ea437441a4875872e3cb479a804d083a4ada41ac43101923ccc06d8f230cd23cec24080c30962111c31480d91d6e06a40568c7310ea16f43168fe11e421bec9b188350a8e13fc1d58b389c97036475b80c91e66120421880c310123ca406d8e4a813b3cdc7338f7d1e6202746a580db1cd23c8a04ecf37013a399a725cf23050609f490f8f3a813b3df4798809d0862030c7348f2301be3adc7258ddb027205b48f38e729c97032479984810862030c05691b10e92204472551b1886202a49298e729efb03247998481086202a47be880d10161d143fb874d24163c8c06d80df1a963adc2258ddd236239ca929d1012155482e14182a71ada3cec0648f3305d24c2c7964f7d8862032479980c30962112c2248d4b1e5a036c79182831ef9399e0648f331e6e399c6a580db01b23c8c90586690ce239a479d8f391e620ba4b5c8f2ca4173adc0648f33090210c406188091e5300048b38fd12155000640688090e8a049400080629cd3032479986690ce23cec9058f389ccf03247998f37090210c406180ad00ce39a472481b30fea399a734c0c91e663cdc24080c3015a02ac0528e691d6e5e447918f2924a3459c7e8d2471d093df63388f3b05d23ce2794c43101923ccc0618809096219a498384531e760ba47964f19806e032479984311e3139a603380c91e663cdc24081250862032479980c3015a399e4048e4b8962114c796896ba4ca3cd2218c4311e69123e6ed8e351e6110c621880ad091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14799841f05ee0e0e135962c85ef00147998f35083e35b20f3c0411d6e00140c68f3281fb001479980411d6e01f407e81f3031b162479a400583ce06340208eb700fa00140f985831e6903f60208eb7037203f472441e780fa06340208eb7000a079c0f840058082001475b41e798e601f40208eb7031a0bdc0f388ec85ef010475b807d031a07cc002c1b91c92001407ec13501f9063600280411d6e01f46398187031a376c09a8e491e6a06e417b81f90706567427b4383831e06341be86f8867f06e48a280ff2c9e0cfa1b2c0411d6e01f40dc81f9035e06b479b8f2b228a0d3407f833faac6155a17bc00500823adc79a818d031e31cc2c586f885cf12740a2c6471e7503f68d18dda800b00140a280411d6e4834177400581fa3cb40208eb7000a06e477f8130841b199479d4005800a3cbc0208eb72d4e376c6a592471d0a05ac0a281b90262009c07e8f2d00fa3cd420e8f390c2e0b9c798820d1f4e17c455886e1246e559a173c6051d5100160208eb72d4e376c6a592471d0a05ac0dc813101ce03f4796800505cb103c79a4005a3ca412479b80051e61083614b849d2311051679a8ef7028a03f47968f23041a3cc41cf930700a610741e693bb26fd08360a281651a9603f47968f2301964b843a786691ada437479d841d05d2188479785bd22c5051607e8f2d1e46129433486711e763ce417494871e6a10740a28e49026a40dc6ed4145883a44fc3268dda81fb10146a58453076212940208eb701fa0834058920d028a4472106c0411d6e02742298c73241a48f43aa8811112e158cb48838b070608343f581b91c9204d46ed818b0df108360208eb707060e2c91e874b1e56027463981e319b608341478f3b0df24b0c662849d02fa376c79b8f3119523a12106cf2b0196019c3fa81b1035a37920a2cf2b00e201cc03a97071d0a3c842398303120503f66a581450fc6352c07e814588a61d3c43540fd9e46114c02190dd260e091477b80fd028a3cbc79a84170cd21d5c79d4145872e11fc1ef838926120f0c35a95df10ae19a42e540fd80823adc09a80fd1c91045e82983ee81fb3ddc91240c9a44a392204ec48309023cec6628f36808301040e68f350a7604e46ed90ab013a032408d81c502ca02f47428f3701e60334b1e8f2d007a590c17896590d7652c491c84f709f2352c3e29493088a3cc2064c1cd24fd02760e69247215501060e68f350a763cdc09c8ddb215603cc06686a30d3a1a840648d4b006e0b94795963d1e5a04040208f2f2c063f4401b8f37035203340b494931e623cac01b8f3701fa045c790828b0139045e033862d1e7601e414790e2808303cc6398131248e02bc742816929263cc41d28b3120923acc2f78eeb0c5a0104790410181e658f4796803707ea4dec20290491e6647549238f3120aa3a140b2949281fb392c01b91f90fd21d3403c40c9839a04e46ed82f7215502761818069067e0c0c03481450f8e1df42a1407d814a027434e807d1d6e03f46a5810102ca032409c8ddb0092045a064c0fd1a96036c79184891e6e01f475b80c91e66030c1068b391e4108360d4856509024d8c3ca82af03c1040607e83651a9503f62448f3700fa3adc0648f330aca120421880c301fa12c4405874d020200dc03d4101841a376c03e8eb7020202a40b2816907c103f60648f3308a603f4796420d81923ccc2448f3700fa3adc2b284810862030c01f816d0ba63cb407e95ed00f503f608080c91e6602b4223844b277a3cc203ec0fd0e9e02a405580ad167e352c01b810101923ccc061923d1b5e01f47968f31088e4ef207ec20d1bb602a405580ad167e352c04e84310e8a39cc09a80fd1c91083604e82e7041a037c77b42e781be1c2a080c4ff05ce0404742848f1a9605a40b58eb71bb6037c2a2870b809e3bda2a2c09d09fe0b9c0808e85091e352c0b58ddb01ee470a247c09d09fe040474282e702ca036475b81671bb603dcb98410185ce059404e80a902020afc0ad42e781923ccc2448f37013a030c1b28d4b00ce123c75b80df1e4600dc2a280fd1c921d44ad98e850e1601e479582e70e951d4601b877d0ea201e2385c09d08623bd40bc888f026a376a07ec0fd244915162448f37013a06cc0da8836891f0d946a580c91e66122479b8481013a10c406181cd0aca06a42478f2b05ca39242e98f2d0e16151441c879721560772385c4891e6e02b4275896b1e5d174e22995ed23b5123e2448f37035203247998565039a0d946a5809d018602a424781dd215603f4098448f89123cdc0d480c91e66159403384810862030c3c78797106220442a384b10dfa112c79d8f310c5a0a2c3fa436581923ccc2448f370902027406180db01b23c8c75b848f05ca3cac1b28281168e49443c7448f81923ccc2448f3701b23adc2b280db1e4610c406180ad1c9242ac78f87930f1e1d14b238ebb0e163cbc3348f2d2442175479d4489813a10c40648f3301861f3c75b8c33091e3cb42448ebb007a1d043a187470eee1d343ca87ab1d0a174c8ed8d9b03ba352c2b180db20c63c8c27f836502863cac07888348ba7174c6a587cf1d6e1eac74281671bb6027407b8c412e611eae2478f2d086203243e784891d761d043ee8c41013a3ccc054810102ba4bbc3d545d3891e3cb421880c90f9e122475d87410fba310475b809d1e66) (ReplayFast.packedGroup 6 0x68c01c80cd01a61e4c3c887450ef2018c0a182ab26f5034e79780cd0042376c01c8e850346059c24884a5085a001403e81dd0ac6130c1fa841900c6270479687410e8a55843f3876901a604a48fc8e49038e580a172c0211bb6111c23182699bba352a069c07d1cba12440108ddb0ef646a40698f2316a60a5482c40d3834601f472e82e51e7600140698f2b05363cd41348f2f074a104c31985a3245109a60d18069091a09a2172c005052e0a8c79180d31e550aae27f855a81a7034c8bd41e789d6375a01bc0371e660e7417295591e76416c24f80bf00fa31cc3348f2303ce0f24296936883cf0e7402683cb0a5a33dc15a41918042376c00281c7037a070c7248eb71d0a059c78f40378ac63ccc0108ddb000a3cb479a819103425b7c068817f0e8e3cc43ca9049082e00dc2408f370af6070c75b8e8502ce077201bcf39000a3cccb6f87491022158c0bf8f31112e19c42238f23006e408a0c8cf351e5a158c7998041800a01f40bf8f3100ea4124598841700823ce20c3cfd91ad905feb6f915b2d71046624f90491662146420b8f010ac101063328f8b1e7500de2a691208043046c0108563000a059401b8d4b030e05fc75b8e850346010479681191e6603540ee818d8f261d14b6f4119806e352c0c881e6808300dc6a581910042063401b8d4b030e3adc0bf8e85034601a40b280210ac6001479980d503ba1e4c3a280411e5e11fc8e394872d560aac1c44041806e352c0c38eb702fe3a140d180210ac600140b28f3301aa07743c98745032214bc02096ab1dd652ac1358d6d0822189a08bc44708ca17642584041873a00dc6a58f33009201bc1fa84091e72045cb938032806f008429781650ac601dc0208f2d02323adc01b8f3306e60fd4a43839d07d654d21b9c0c5000a39cc1c587471e6e1e544b04037806e3a140c081e7804206366398c2b1e6900de08c8eb7006e03140208f2d004205942b1800525721e4c3c887450e9a39cc03d83f5088e5a7a08cc165004205e47428f29031a010c79980c5000a1d2c3a092e11ce63cc41fa9049290d010e00290cc808303140108f350082392402183b102ca158c002807d242e3ccc2c48eb71e3e1e4c3c887450e9a39cc8a9807b26f63ce4223810189264422020cf35004205942b1800501e6451479b92171e66162475b81a903ba1e4c3a281011ce50086002833f07ea00841e68f2d008204640b281e7088e118c6a58043049f39cc062921483cf00840f3804082330104010807d0232118c6834119867e0084020849107ea352c002807d098e111c899404180420cfc02080f31e6a107c1278119009e58b2127c3cd1e5a00f4798833f07ea00140b2824f1a9639cc062844f2429093e79a8f3100420cfc2098f2f090a107c79c83cd1e5a00140c38eb7019a1814926404180420cfc020841f1e6901067248f311e6a008419f83f5000a104c797824f00820dca127c021067e104c79784eb049e3cda198c495007a3cbc9a9800500fa03340d293fb22a649343a08fa70eee1fd49e9827b1e56030419881c302823a12127c021092a0cfc2098f2f090a0f34796839907ea01f41c187410fba093c2634383800a0e0a1e6c021067e106479a402180423cd21c5c0d5000a00dc73987430e8e1d343ca807b25c24ae422385e4800306a406a8005101a203c00087450f2a39ccb55899f1a960aa41c4ceeb04d63c8a1b2c0050e8a0e0a010cf330042046c00283891e5a3adc19f83f502ca485c6a5817f1d0a01a40d1836487133adc1c58389227e39221c4c33f081e3cbc20e83f5000a4b5c27584f71e6e41bc1c4855709fe06940b2877d2b664e54742438b867e103c797841d00a23adc1fa807d02324f6407380f901e63a147168e4925ae13ac27b8f3720de155c27f838b0efa050c0b48d4b24c61194933438b800a0e263a383839ce60dce6a583831ad90086799833f07ea001403e83731e5a01442078f2f0712468408c90351e6e039c72484eb00421e9a1c4cf3301a23cbc0028165030e05e46a58e85006e39cc3a087430eee1d3403d92e1088e3cc4b1e913f01ce39240d5964702864ff479b4373823600140b28187242e352a1b2c0d5000a01f401e96df1b361d043a383630f2a077425387f504f60ab415a8f22867f13d479a411781f203dc1ce8c73022d079e03e81e683e700142ab8a2f1e6d079e24884c681fb12542634041a2ee39ca002cf3501fa352c0628067000a3ccc0208eb700fa16240f381f3234206840dd81b91e6e3cac724833f07ea107c20984191e723cbcb018f2d09d60e5c1ee90dd21c20a041458f2304be393a19fc0411d6e01f40028f330b12079cba981f283cf010475b80051e66162407e8d4b006e031403e816503ce1324260847b092612442238f2f1e6201ec1cd857c85ef4df479741e7800a3ccc20c8f2d08263cbc1cb841f1e724d4c1fa80411d6e162407e8d4b018a019c9838f231c9e5a4490681e704be078c7958e85051602840bc817d1e76376c39b8135036a392419f8f3683cf4d4c79780fd1a96031403380051e66010475b9691241a078c79580a1035a3cec7d3828f21bd03f60028f3305ee118c79881e700823adc07e817b1d0a061c6ed80eb031e059463981351c923cd49418365067e0dcc9158f371e563c8c24385010502033c39742f783ce001479984c11e6a)) (q (ReplayFast.packedGroup 6 0x1d043f3876907be3e9c5618f2b034e5db479080150386071c7428e4901d6049a069c3f500023cc40208f2f090a01b40108ddb000a01f479680d3092a107c79c80cd249a454c9a98fa70e823b6c3fa827b0182070c0e38e851c92059c19840d39e5a000479880411e5e0e6c242800501a63cca020c0011e62001403e91951e5a0e640208f3308fa034e224840b2dbd027688885568083127c2bb9154800300846ed8f35013a3adc0008d4b02da00fcbd280011a96027475b80211bb605b401f83cd1e5a011c79a800501a6111c9bd824e800301042318f33013a3adc0738f370aca120406a844702d6000425840e781ce3cbc04e8eb70082118c79980d51e6a00846ed904902320fd420b8b311d0a270427f82e50ac63c042ab411983860462073c0211bb6027475b81551d0a068c07580690286039c02084631e66111c1e68f2d00ea01f463a818704f603040e48f2b051e21d4145418787ee11fc1cb80d5008e1fd487087590fbe43741e18799043a54e20aac1430082119c79a8c7302aa060c37c85790ec10556073807d00ea050c0e180c10a324bbcb44815506b215820a1c04108c63ccc1e68f2d07ee11fc04e8eb701aa111c0108ddb000a3cdc0c381a90aca07742588167101a3a1486e81e72611039e02084631e660f3479683f708fe027475b80d5088e00846ed8005093610dc79b8187035215940ee84b102ca059c4048e852c8e52547244041813a3adc1e68f2d0042376c002807d01ce3ccc06a8041017a11ec24c849b093a3cbc79b81871e7606a42b281dd02ca059c0488e8500325b7c926815d0e8213fc41886430a8d010602080e71e66027475b80211bb605ac0a18f2f20464eac27f88328287039c799847f079a3cb41cb80410a66027475b80d50042376c023842d000a31d4b6f924d0e821f9c3bb93090d6a06342b187611d0a01a407581a302ce050c8d4872b2a86134c15c859f10e5063600280e71e660f3479696df0e8e1e5423f8041013a3adc06a8f3500ea00846ed807d0322030413d818d1d0a1d8428c8eb90af2158401783ad2af64a2438c418d80d2068c0b3975e8083027475b80e71e6603541e68f2d0042376c002807d18ea3cdc24081a90aca061c0ee816502ce0244742801d080a5b7c000844509621d0427f96f50fce20c42a38fff00823cbcb2387991c925114ba5924280833ccc1e68f2d1e6a01040e081bf05dd061e1e68f2d000a06320b5c3cd1e5a0fd41fb90491e5d039e04e8eb71e6a5e94069409d9e6a01f40b58d4b013a12442318388813b0f347968f3500ea001403e8f3301a203240738f2f09322cc482484171e72061c724809d0182068498a409d80fa001403a8f351e66039c79784991662412420b81871c920f3479696df0e8a02ec79980d100fa06ac79581b1035a02745a9976d1e4106b679c859d1e6506ae79c8f33054608320c3c1872311039e00283cd1e5a5b7c3a087e70e8a034479a807d0f32039c72483e103723a1403481ab035e06b479b8f2b09361f241ae919a835711fc03a807d21c209ec17380c081cf11fc79a80c9000a0f3479696df0e821da43a280d100fa1e9c79b857b0ec21f24742827b00d206ac87040c98042376c07380e9019105ae1e6816b07ea41249bd416b80420f346ed81b31d0a05ac7968047000a093c223838a8367019c79a80211bb600141f08e4901d208a479b81b30706332c13d83eb1e5e580c27580c50eb50faebd28f3487073cd41f08e4904523cdc0d980211bb603a403383cd1e5a001403e8f3301960fac2408f2f0932412469c83f5082e09ec860838287d70fdc23f83dd8f4e13ac3b987f123f10f3679a80211bb60014b738d4b07ba3cbc1e68f33007e032c0b6816b1d6e3a14a4396db0e820f84724964704523cda1f0c0fb24490f3679a83dd092210641e643cb809a0f421b9c57f098d0b9624f83a52046111c03a80211bb601f482491ed07ea0dcc0c881c3037a07243c8878f0f2e3a1475b8f2b0e9a20440b382e50f463ccc790862d0962120c79d43738b4603042ac8561295a2d2cb4e41298042376c0dc81bf10663ada01fc03f1ada0f840948005111e46cca4341299dee00fe0108ddb007e03a472480eb1d0a06fc07383e100ee001444783f5290e0e741f7905b244a1b048b2952b1dda0cb49e3403f9e6a0f8479980211bb600fc00281291e62112c12783f5290e10241ce91951e723cdc17480372366416c2798eeb1dee506411091651cfa18e41e4412987c23ccc06580211bb600fc03b800507ba3cbca439701049e1d043a184470ed21ddc3b2811506e63adc0948f370f4e39248c692248253008400280cb00ee0f7479797010af61d8409443739e6600140108ddb007e093c22a83e107620f2c1b98f370ac61d84aa786151d090f867998f2d000a485a094c1291d090f762079048855716241558eb6879b117c06990f31d6d0f2e0108ddb02da15941b941298e861d34094438b8042376c742816b000a01f479692171e663cd424883898b12131a094c0211bb605ac97e40d381a63cbc0108ddb000a01f406681290e821d1c3ca838902ca05b46a588f925ee14649bd8f372c8e39240df92431cba096419295308713124403e84c7055700142b1857703ba06a479b4129819a00846ed80390922001403e806307ea1312069c0211bb6001474280eb02ce) (q (ReplayFast.packedGroup 6 0x3cc40028095adbe1d0402fc7dd2615010e01f8eb70af601f407e40418042376c72480e900023cc47978485007e3adc002807d088e010479980431e5a4dec1ee8f37092a0dca023c7ed0fe2415c3a480952cc1010e72480411e66111c01f8eb71e6a10649174041888e0004798803f1d6e112c2248d4b1e5a013475e8e8501a212940108ddb000a521c01c806300861d0201fc041008e3ccc2b280d500023cc424381a900da00846ed800500be049487090cb238e1e3c3b690e702ca059c0f08e8501d6011c01f8d4b012e3cb403e846f009a3ccc00080410a6631d41ce80a31c92031c79a8f3b24ca19a433080bd1e46407c91d826304da3372051c047007e352c04b8f2d009a01bc07d9495248600cc19082ff062a07f43d08f2080bf025c796805f0146392407380eb222e3cec14180d31e4503ae02394870e8a011c79980d50042376c002963e81cf011c01f8d4b012e3cb4026806f00823ccc2b280d5035214cc00080211bb6001403e879303ba07840b28167055a11bc7428f2304c609ac07d94952556085c28e40a384f6011c0208f330aca03540d4800500fa028c79180d31e76031c3b6879322a1031e0108ddb01d2025c796805f0082001406340d3808e00fc6a5828904c63c82051c0471e6619a40518f3a818f1e9c88b8f2e814700846ed80e9012e3cb402080471e66159406a81a9000a19c41568f3903c20ba43c98f2f0eda1e9a02fc0971e5a017c79a409780023cc402080471e661594002817e80bf0fd4023803f1a960104799856501aa06a4002807d083a0d943c9880d00be0772023c0410352000479880211bb600140518f2d008e025c79a80c707ea104c0758f2e818f025c0518f2d0082000479880211bb6034c6a580c7089e3774096874a81a7028c0698f2f26f603b2069c0d301ce3cd2076c0970042376c0518f2d008e01040d480011e620014075c0cd2d961d1403140e7800201f463991d5074e00bc24992f108da383c378818301d9034e06980011e62028c7968399008200846ed8e850a0218543c087fb1bda0ee44e040d38042376c0518f2d008e01040008f31000a039c74280eb02ce1404069811481cf033407381171c923cd42c08563012e00846ed80a31e5a011c0008f310082121c0d4853300da0014baf90e102ca1d14a4a80630a3a4dec26b91d4822f3cd407385810b0e158c04b80211bb6028c796804700023cc40208487035201b40028c7301d204cc3ad816509d63cbc8ea802f074e03b69498ec881cf025c0008f3101463cb41cc80211bb6011c0208487035201b403e84c10992111c24980cd21c21f8c9bd83c081a71d9c30a4097812e00846ed80a31e5a011c0008f310082121c002811707ea018c3a080e71e5e4934b238f351c92107c06980ed1e723c8c9a980a11f4d045e0518f2d0002045c203937b1e72124c1f885d524a9045e0518f35012e00846ed8f2d008e001403187470f2a13d415581650c9903b60008f31037e391409440e788263cd2069c07d050209f41418f2b1e423cec03991aa814701040d480211bb6001406980a31c92039cb52876d0f26045c13d809701d9045e02080a31c92039c0108ddb01d200047988487035201b400280cd0eb5039e27582f68147039c1fa80d300023cc40208487035201b40028c73019a028c74281bf022e3ce479a937d024e3cbc27f839b292a058c0a1975f2d96158c29a90dd07c616f431286d1202a13020a1c07100fa09ec06084971e760a3c14493a51e55049e9be8f2f01463a140e6812700023cc407380cd07ea034c0208487035201b4002975f2196158c3fb934f088e1302093c0fb037e01c4010807d04f6030424b8f3b05060a3c1448f231e563c84911831526060cac13193c6822f100417b40a3819a00846ed80d300023cc40208487035201b400285010c2a1df43bb80a30f1e09ec076c1db06c60aa49118f2281cf034c0738e8500e203b40df80011e62010424381a90042376c002807d0072033403187410e8e1f9c3ee812d0f2a09ec0ee80c109263cbc1cd89850a6a10d2076c0410042376c0028e490072033403187412c8e0bda073c04100023cc40108ddb0a022702069c0211bb605940b692f71a95017e0b2811724c5010679a8f370082039ca438f3701a601f402f40e79e6e034c0108ddb000a01f40738039019a018c3a1874d01da12542bb84c3088e11ac13440ed800a00846ed8039019a018c3a0876901da392407481a5024d03b679b80e7007e352c026806f01a62d740208f2f00023cc4242839b000a00846ed8039019a018c3a087e707be1ad4036807d18e631d40e38143034630cc0d38e851e5603ec56182ed1e760e8c2e2803303fa1cac07680ef230213520a1c06f00023cc4242839b0fce0f7c036807d0fea09ec06084a3028900fe0108ddb02da00fa073c07d01ce125406981550991039e0008f3100823cbc242839b01a63cb40aa80e702860f7c0368f3301aa0e542de827b0c8e3cec25182bb0cb9055679680011e6200142b1857702fe3cca0a1c0d300023cc40208f2f073612143f490dd101a039c2b185771e66035422484b081cf1fdc0008f3100fa046479984950986111c073842e82331fdc73c80e789fe0aec2ab40d381a60fd40008f3100823cbc1cd84850042376c002807d083210747998f3901aa00e4031935306ca) (ReplayFast.packedGroup 6 0x4645a142e585ce0b92174d12122550b965bc8b6d05ca2d0c1748acb066a139c53e81d51dbe5722174cb79057e230ca9192a116ca0cbc09e95e116b90b965b6829105d20afc44682e5105a0bdc0ea8a7d12763e345b2813d22622d7217bc29124310ba656581a116f10b9e5bc829105ee210c17382e90fa6227c56542f796860bdc56582bd064a03245bb42f796862de419a84e714fa214450642e996f20a4442388430dd641dc3e987c305ce2b2c15c93f72cd6426453e813d020e5dca173d52305cb0cbc14892ca857b0afc4978b790c2e1aac36288791ffe0cbc42f94450c8222645ba42ab86224d82154c2fb2b5d0a2e31e873b1006213c6e083bb0b32115a144c13f2e2a4a9a13ed11f2a4503b640a882701d909ee3e9910684db2b2410b42698c7655e2103c6e50dd61f0c340966b254e150410390f484a3447c18c424fa2ca4484071922316a654c2114d165241d085e10b80a3021e27aa10bcaf3041b430c341970a83fb4d0c34394f883e7133ca3f41af8c7a5af20c0cdfd0dae387a023cb050145002670980091b4d0106020854b0e3e2342020c54b008252e402388c509e24d2c29386b70d4e5084b47896703e602840c081af0dae07f416882d70d4a146c31b82651dd107f602081b38a4e52aa0d7c041008e23142788ac68303149c02094210a96011cb4781b30a4218b47f284d90d4606049a593db118a13c4a5c81f3018203744b386a70d6e008c05081af04e64c3c6a441f38382269c92d4041808e5a3c462934b22f21afc02084b709f1079e2e38d988367152c2938491092e27820c0c11b03661a6c3488fe503021c7c8e541b3808e5a3c293854b269601040d9851d1fca34040c084b716e24aec221971d2956004430e95350576076e66b83fb199906ce34a832d2e39032e16b86d71dd1011e02381b30c3d021606585d2808f508435f934b010a19540234085836624fc2c494210a961c7ca6d917911a6149c0f888cd01be0364042862d04e902162a5871f29b6149c8bc88cd0b4e508435f893f26961bd4b4c93af0c5a09cc04295db09f106ce35f8041127e1624b7694210a961c7ca6d91792696149c35384f12886259c32a957b010a011c5a28b3f0b4e2334352862d09b206bc1e49536835f1b5c8a4930f04e506b60bd9354835754bc1ab82bf1afe03fc5f741a1855e5c920c8cd510a6e49d20c6c2fb030f3decb62871d069a593ca8a964c830714b4949417f839a50120b6d6ff0dd505ae08894dc82cf04444e84155868a4e720a2c6f50d2e0c7a0a1cf8b113104ce9b993ce825b1acc29c84cf0dc6535c95a9541111a1cfc80181a701aa208c241828f2e6a13ba094c51b1ff504960ec900d0ae1045e191825106860c7208ac111154903b62688eac80b318ec02c81251592045202cc63b022e03b408a8059020e4e7c0948a4f2a322ef2094cff512e2086443d87bb023103b612c863b022e04a45de86ab12e222143ed80ed057a435c09640eda73e5314b0882bf04324a04076412d8c76045c12c92a926fe0734153836d2c2203b2094d51924ee293c083939f118625c451e887b09a22054413864509bd049631d8059020e4e7c08b82b90c76049410c82c90f6e2214093c6170d95049695481cd0a620cb49b38119103e1ef43dd82a710fa1f4c1b686c901da1aa47a241198a620cb40478a550579045e31e863b29ea509a08ac9ed2a322b7a076cb152a3227fa075c08904e9032629694aa81472ec406480eb01da0bec8dc80a281db032458980ed01cf183c07340fd8dc65c2a075cb4f0c2603ac58980c901ce03b6b8586e3176d03ae064896905f60d04ad792732e15039e31d82af2e1656d43418f92814725a406482fb2b5e028c5d840d3866a4002064cbb10c762ed4b638bb0818f18ec11096b30d0e3ac2051cbb3176e18ec32185fb01462ed485492e5046a247a051c32904421c945d982fb0add025e20890b8812b183c556407d85460d7c060404780822bf2021c68726ad01062a5892705463bea01fc4f719c900de1a68390804338fc09b8eaa800b374411f8de880033cd401b802100023cc40028413081e3ccc04a8f2c806f00dc7998041007e3adc03e915f1e6900de0008f31006e3cb400284052dbe05fc3a087430ac61f7408c82bb1cf25d4479b4041806e3cb401080011e620014249849f1e663cdc20296df02fe2d743a085352d5d00de19f8041006e0082020d37d00433cd4021803f1d6e01040008f310042376c002807d244a0f8407f91a11d0a3cdc29285012a39010e01f8eb7008206e40008f310042376c002816500723cd491280c907c203fc74280430af6162479b8f33290e06bc28080d11375010e01f8eb700fa07e4b278e6103e501067248f2f00023cc40108ddb000a00e40218041008e2612020c0211bb6010472480e900023cc4797839b090a00141fa9487012e3cdc3d3944b0ed5025e01f90311d6d010e04b80411c923cbc01f8eb709d63cdc79a804307ea40c4a4340438042376c01c80011e623cbc1cd8485000a010c79980d10816018a021cf2f007e3adc0008f31000a40f402184ff08d64d3c6a587f90e8a39ca04bc0211bb600e40208e4901d200047988f2f0736121401f8eb7000a3cb49bd83dd1e6e06f479a857b012e3ccc81e923309fe4d3c3fc90dd0fc64af41e185ff1e72107c15d40978002)))) (q (q (ReplayFast.packedGroup 6 0xefc16644678b4617548118630887b0f1421e44659eee4462231c2371e191156559811117810e5629c8643072a2454255943d09d9113e5e98ae7066a2c7a142cbd1050a2f821b4cb451d390b9635f8efa84ff1afc192955106ae54cca6d81c3229e1c52102d099042d03663058ab081031afc29684b907ea111c38f80410ac6081434b80810e2e1c4c97d859306ca483416882a32d5a187c74a8f6f1f623eecaf280d709020004258827f22ce2022040c2050a5a12e438f82e5200a0da406c82c105861f1404094ca86d30814350852d0972153c22b804117360b9438f900506d218da1b7c37703e10da6b7287c885cb14b425c82050d2e0adc278857b2d5a187c172906105f90b9670193ad1c7626349cf42058a5a12e4227912f0dea115c38f8041040a0b9472b84f126d64bec2fc81cd0702153c9ae83b108c6391c22a95e52b3238ec9cf863b284a0dbc429832f0fb60da453344638a5a44bc54081eb06ba5a4a22ac20505ca113c9b583810a5a12e4278935d078e4bec2a7871f0dea44bc22b80411c4e391caf2959906de1c44bac822508690dbe84182f90c52008a102c52d09721c7c22786f52d3244bc22b83f50ac65ab430f832d08aa0ec41028e231c32380c23f82fd1cda0dbc1c08f7b1be6381c6e4846301ca55ea231c44708ca3874068806d16f508165208e3b273e01641024455897256e2227d19d089e12e4296871f08aa153cb56861f0e2e164c8a18cb888ab14b425c912f089e115422b84632d5a187c65c82fd069a07ba231c71f01825ab430f8cb905fa4cf41a68f7b0af63b9a22bc71f0aa2542c8384455897214b438f858d0a9e187c8de444f8d4e4672225c2af13fd10d6450823f04723732218c5d523c65062217c23f1e0d102e14b8e3687ef5a8c87743d582f2046a198ca2513ed0c1ea36823900010a461df904e8323440c10b41578a721b8c4a4842f07ee102c0c8815713520a4421a883d2a1e0cc452542918df61b8c2b184b3076218e45998b170c76563a0abc9a903220fdc8fd816502ae102c0c8861b0d72168c148813f1372442c4148641104217b41ea93408523186c29c86e326ee2c9418389fa83231b8cb85840b086206441fb85a30df6158c2ab8539052212bc43f915d0ace0cd4320883d0c62209c4dc8b2505f652f42308fae832310bc21a883d2a1e0cc45ef8291177212bc0c84331861a18ec198812d175510d621786e3104e46dc4dc8bde8863102c35383f702ca0bfc37d85630a5210fc21895dd0d3e1a8434c9299234e40bc70d4431887e14a435385a3000e1ae4a6786a31c361324ba994d888170fdc217840b0df6158c55885a3086210d4294843f2dd2533c32086950d361a8c70d84a522b910d62058539086a20f4a878a4d0c760cc48438b6888630fdc217840b156205943718431086a20f4a87970b149910d620586e3104e46dc4dc8be0886347ec0ab442f8c8656b4a1e839511462104a8784ed144d0fde217843107ee10d429c86e3089e074ca06844b1729113e50d844b8c364dda21ac6e3086a1c0c58491b7107a543c4fa44358dc6227445291b70fb6518c58444318dc610c4b858290886314e437184af0ace20f43d791b72c0910be205895d0dc62e5ca7091b7107a543c0968b80881714e4371865f27310fde1fa8643287a13b45bf41ad835a05ec7ad43eb93da048407e89f287cb1ae4afd428b87c60a2c05c83e3051657f44f789ed0b36277c09089f307ca18ec3218f93055e3b12145c9ed05160f741f1428b93c60eb44f6863f024227cc37183e5051621ba090c121042e27b402095572e1504864f689e513ce0fac4e3863b0242555ca1592b482430f941f183f713ca1f944f1863b13ce133c1f589c7024250ac61a909687ef27b41f183f70c3627bc20589e5249e279a205c3e307ee186c4f783eb138e278c205955714fe0484a158c3088170884a9c43f78c760f8c38e86b707ca0eb41fb89e3240e0eb41f19557139614a44f396bb13de0f5c66a86d719550fde1d6863b07ca0eec145886f016e27921f5c9e707c60facb0689e287d70fac4f789e5249e27b21f5c56307c61c741f285a30c9e27b44f286bd282a1f944f143e58c1e27b21f1c9f1112a27b21f0c2af1ed50f7e4f689f113ce1abc4f284cf0d9221ec40a94590bb6271c4f18617065a023c7fe850f13d2010410b43dd8a5a1a9c39192930c760eb4a5e901b07ba277c4e486e705725c844fb43dd8c76183415783dd12b222e4202902087bb18344f289c7077a04441e6c221059e24449f487b48783407c6d586eb054e08643e1967304e10eb64df8290813b10fc04e929887374e7c1fa83bb077a281c0858a8287335d2c1b44395895e57d202dc4d30a7e218c9f5889d1096209c02d932e871745640a3438983ae49ba0d6c1b703590e0e09a891a81d70cb4075410d821a539a18cc69906310dce19694a083df1c9c0f7436583825ac2003c651000d0d66033879c86871acc625433fad1656a2198c6e51d9d0c862fd96e286331a4ca2843118b520f9217bc5a31f9507be05481ee85cf0444268813f2b1222ac99d42e589e240ca15ec63d0d8d0a461728b03057a2ddc1a08acb05722d4414882e721124f9417b8b4285cf17f45a842bd85ce0af456542e796f21aac30b86c510f61eecb1090a7264e086408382e71dbd0bde31c8b6485cf) (q (ReplayFast.packedGroup 6 0x35ec6c8863121f6026cacb806d00ce346c2758d851b1e46fc2f48d93047a353a04dc929131e0cd4486409382a20534295805b065a07e40cf911904f23d7415a405b865a1a9c049871d27e2016c047809b00d201ac103817b12a638bc487417b80d201b4372817b24d9081e034806b129e38bc483417b905e1f0c41691f32a92240204dc05b00d201b4489899523e61f04416926d12d902668f988fe8127023c0498099013601a414d817b00b60c8c498820712a90c8e034806d00ce01ac27987fd061e151c490417b936205ec4af405b80b65e2a14dc05b011e14ac19185a7011e01a403592e3074a17642f88e891d2e099c131829b2d0228222f8c06900d612ac4af8901254e1f0c452870312a1176604785d90956176e4af83351201176619686a700d201b40358e9f1d12098c31693f11d163a8c3338e910da63a822d3c97b1b423f721d2c06900d6248447f863d25190c8e04789550c7a4b8c4d886e3126201a4035927b042d016e2d3871d00b60c8c0a681510106022417b86310c6e095c00a88e68647169c38e808f00d201b4033806b06460e9427987fd061e24844af85479202254c84092a689e701a403590f109e624ac4d092a7121d13ce878907d00d201b40358c490a12261c48e43a58126026404d8069126225544d882079322085c31e82068647016c2d3871d0112053c184c2f7081905ee034806d00ce26844c7830f250a44c202dc17b0b4e1c746d280890d4e016c28d88e70d76083a02dc3a50b4e1c740bd808f00da019c86384f300b611644af405b80d2016c49a8913132a260c19a95e080b7408c133871d1b4a25ec353806b00b60c3435c85a3286e390c2ec861b0849016e10c86b100d201ac191805b0a722484184890089e7020c04480650296053c0a18acd2df2548a02dc06d00ce166c96883bf12c6016c4b243a58b4e1c740bd82671b4a020c044808f0d4e024c04c809b00ca01a44988955136209a44d283a51322081c10b814b02860c3402d8980874b24c4034806b2c2a054c28d88e71fb6085c10786410d524eda0bdc5a70e3a023c032806900d606140bd8931062326c413482170dc649ea0c2c0830112023c971814b029e09646a081430a760bdca3d417b80ca169c38e8da50112023c0bd81850e3a25ec188839f084a1b44211417b8b4e1c746d2897b02f60cb42798031005e16a422183a5216a176c3168547250e18846784547a8e61b4c36885468bb744848f844f380ca169c38e8da50112023c0c2c18523e213cc4739165088913ce041808f09e65d640a684412e9e40920c2c17b030a022419686a704ae18bc019900715f1176627a8f5916b63d7a2d3c18513310c8e4c1890d12a2258c1df8972828b0c8c0a285a7117e17c4471810b0b8217622d3c5db0b4e17c445645a78bb6043c2e085a70be30cacb1c45db8b0e1e1c83b881702224ed22c3c06900ce4a520a2c58711ee0c8c393806700d60ca44ba85db0f8247cc48c82590be2472c0a28c0902b25cc40888c1e8be323dc034806d00ce266c2f2d26d105e1e3494a45db8b0e23dc03480670f164a522c3c32300ca01a403585872c1e26d4349863b0bb64a3448c45dbaeba174e12c8c4e8b0f0c8c2c389192c1e1a5c497458780d601a4a2f822113691526936897486470c8c2a4858711aa15241918587133625d42cfc10f1805161e2cf85d30b0e20bc3e191f30bb30d0448345d380da01a4936882f0f8620ac4018829102e300c39286a700ce566c08891f3116622b480a830f1175167e2cf897c8b834a8c8f9459f918e25949f38341121d161e034806d24da3fdc4b14549864626b44c8898109a601a40368509105e1f0c8f98341042d0c8e191854906821c943538587123a1b8c2cf890700d2019c1e9937111b5167e31e86391201161e39286a70b0e4dc4034806723e61efc3e088030f164a5447792a50b3d161e05191f30f7e200c9528639129d079e186806700d6079c2e08d471a9a18b42df8d5283cf0c342c3806700d6358c31681e68b83019c2e085c31b1a18b46ac458780da019c8ec8d4e8a93161c47b80650ba63f9c0a982590a924a848e4804b16b1174e4da8323123247cc878895b1385171e402929c8b3b226418645878646270c371897500d2019c94a83d30f0643c48f989191186257431f89b4864701a403385870b3a0c8c48c91f30f821e2c2e388f70b934a544ba45c7864624648f987bf100614ac2e492a512b90c8e3908323068e419c4c585c711ee054cb05870f063a18b438a45c780d2019c4ba8111210a4a522e2c5d72c99169e1a088da8b3f18e446f459d80ca0aa22ccd0a31219161e03282a91359068e0d181a91d2515f65048253010615548394579865a14ac50492c511cd15be33995e70acd156e6d589f1021e2b8a2a6cde9026a39422a5c52920c102ce84c83ea816301cc03a80b1016647f22a3d4490759151607190508a874f746a14541a28209e229dc03109e716ac12b84f28a333b3476a85af1d5513ce31996130c6d13be74083ac89db078c11544d582364d4c4578e02898744dc1c944b798461be2259c18f2639129eb60923c89370824bad44998c0a183c525448f88462d8a244c48923c5104620891e2891b1a9c35b96988913127c8f6861b1111121e1e7804d04f1121684583ea88df088450c446d8afe50fa166c2210c7e) (ReplayFast.packedGroup 6 0x28a0bdc09b00d2019c0e4897882df05bc93c878321e247ca0b7c057028a01a4033816f11b9026e02b8145013605ec46e81e5118623fc0ab892883cb05ec0a2809b0dc624842e392a483933fe48f9417b80d201ac04d817b24f21e0c87892a70f12200c3c686e300da019c1878d1912ae230c489417b81361b8c02b806d00ce05ec461845911bd05ee02b809b11b6024c47487c32315026e03286a700ae051403480670136237449887230a4e4a4c47f816fa3e61f043c58151a52a249204dc6e300ca026c19288c3036625544d2863f00da019c437880308b60efc051409b80ae01a4033809b11b6085c14581d1021605bc3c587d92809026e034806b254e1eec3e98335220d024e02b814500d201ac46d92a711b90196032863b13690196032806d00ce024c3c487830f1a200c87886eb23e61b8c48c89c3118601044ae830f1359024e02b88f700d2019c2e44065933625d402b88f700d2019c94a806900da1e0c83e854880af0544971805700ca257403680671336026c4158803136a18fc22d83bf12e901960a8805702ca5c340498145127a023c4da80651336026c414882b109a1cec67c82190c764904ae68fb906190196047806502a641d47ef8d2f2392079421b90b082a3015c0b2970d0126051449e806500da019c48c91f30f8220b404d899b0082270c19a815112ba023c21f86011af649a46974151a3e643c437396f48137015c034806d0a91024e02b89ad0126266c04d882f0f8605448f9891882a3015c4d6809313361b9404d882d111a0594b86806700d60afc56489c30a6e0964a9189b51e7a18fc6b0808f12b9026e03491311315024e02b809325c62462049c14500ae24f4034806b0dce47cc2e0945f0f7643c408382190fa62364b7a895c80af05144d9805680b7043c05140578d4e01b4033806b00b6015c0bd81c90126356c697809b29725064b32836502061c3204dc15100b6024c697806700da01ac6ad817b013635ecb28837a813701b4049806700b6026c6ca805702f607240f38d908137016c033806d012605ec69792691af6054402b81631a3607246c8809b09d636146c792651b02095411d8e7c84ab019c036806b21ee356a11dc06700da01ac6ad85e90baa353c6c985af1a8a097c11d8d6a82a3015c0bd805b01260724562806700da02fc69781631a363644a5a8d7b02a212841918d8482a301b40338d9103ce3652049c17b00ae1a9c04980bf017a560c24e836104aa05449698e650c5e54b2049c1c902f6015c02d86a70126472412a829b0d6e5834a5c83652d050a6e19691c90536019c03592691aae0e949bf912106210e9603580672392058c6898d6120463564191c4eb01350c4685a802f01ea4474954844485370a5c13a425580b647240e4817b065a506412a912d04e90956033805b00d635940e494191ac205ec02b81e71aad024e35d81c902f6015c31694190d4e024c454815125a63994a084151839250640bd805700b601a40338d351a6e079c6954093839205ec316941900b60cb40348067012614c4b3e82551a6a34dc0ce8d2b0dfa041c0a84255865a35a4bac805b00ca06dc0a487f30066013c23c4093839250640bd805700b61a9c0339023277a1114b41802f04aa058cb32829b01360c4468e8d891b0613a4191809312610c8e03684f31076159c191895f1342114445b43118136019c0f38d8d09d6348214dc0671afa35e468b84eb1302263c29b897c84ab0724a0c817b00ae016c03480671a6a34dc0f38d2b05a234a20f3c6fd013626c429a89a08393015c02d806900ce01ac0f381c3039234bc693862d2106155a0f3c05702f6016cae290470d4e34bc85a92d31d8600b4352855900ce01b405f84a3093e168c0f3830c82f7016c0bd806900ce01ac0a58e8682f7016c034806700d63a1c0bd86a7202a016c033806b04aa0c546aa86d51abd095612a817b0536096c9bf82971f010a6e0a7805b02f60cb4353901505364b6c9ad93b900a20e2a14dc065029e5e0c14d853108be1514bab429b80ca21249b2417b80ae016c353829b02f61adcac1968304b20e9418991c882f70a6c0bd805700b61a9c033806b0622135c12c91c91ac20d942a386bb2d05151e02d8067000601ac24896331aba34f42b280a3021e232a26bc05b00ae0a6c1d2ccf91f0218a4b18431180d2019c0358da51d0d0a6e02d806700da01ac12c8d5a83cf49141198d4e82f7015c02d8cf90a76498202bd2e300ad05462e0891c80af015c02d817b029a0544196806500da019c035843f268e18049b28d5b053a339c05082572f0609e48b893c482f710fc6974057865a1a9c02b871d27e1015e295805b065a01a4033806b074a05ec02b819b1a4e59f469585db1a5e01a403384ab088250fc698417b80d201ac188409393620cd410b405782a214ac02d8093234e015c34f96270c5e09da02bc093234e02b4353852b203205440a6805b065a0194033817b2c4e110cab1827704ae18b4019829b247e01442bc80e303ce1ae496386a505a635cc69f8d15026e015c46541e796625c5c0f3429b8886016c29582770c5a02b43539019065a019cba1961b11c256dc8b7829b166257ac0f3c1e70da2108c310429b8d4e1ae496386a505a635cc6bb86691acd09de196827704ea4464b0d417b865a016c0a693210a5601b403384d70a36))) (q (ReplayFast.packedGroup 6 0x15c3ac401380ae004a259c0570fe9127e02b875e8867128c388843288bf3934035445b80d62c840e88a9c88b3098c25944518a9e2e6a166c3bf044218fc166868b0d1a16e4a4c84e2819318f425580c8888b5c2c110959087c75b5c55843e18df602da1efc1c1038652e21e9c6d71d010e960508cea87332fd47bf40b782aa0c8c1de863b0c1a0fd405b931e80871ba4021437b978e2bbc5d693e700d5020608d8080868b2ea4a768a9e86470a2c1a2832286cb02ac0568b66868b0d141b28b25159252bc5758ba929da2a7c1bd8b8b0c7a4f7a1bdc6170d9d0d961a2863b0c1625fc5648abb1e821f548928219020e2b7453a94ed15a6521446c917e868b58441a286170dce0d1e02c93a0868b2bac30582211b165b1457642ab91262a1a04dc347013624cc15543238516039c5f080c72e162ac449994b285230884148430f82321ee446c40e7861e05540738323178a4f9c5648aea86872f7cafe8bd88647039c51e430f85760c4415d89fb061e57f427890a1164e2c44592810f1e490c3e187831116390c3e0aa830f06230d349bb82fb0c360c32187d3e70e3a09fc55d430d8e3a1adc38b95152a5257ba165cbd92b862e2a145c28b17c50af610a822c8537043c165428bae160a263418687044229da136c68d0a1d0956ade811a847708ec11c82451ea108ee7938f88840f185c52041e7821e0d0a0f2c1e52c2e3dc20f2c6652ecd07267dd85c31f4506ce4e5861e82f72c5458d91af162d05cebb78b1482df075c051415597520554bb78adc82ab2ea4110860f0c76055498d8bac82ab2ea41a08b1101ce2ebcb85415186560d140a581550336098cb82414597f201045f540c99b564c9c99c8865048219da035ca4d01fa294c0358a0301920fac15c96c5131a2ac2064c06b2c22280a04dc34706561c8467a8259218a3e04041831d038655ea035c06b149902662ff94de80d701ac51f86e52e15024eb90868d212d01ae526806b14a6024c50e863f14560efca6e8a412aaa08842ad409380d6294c0208a4706c628ac4e58a3709ee2ac4267859b0d6a024c1ef870713b607d408d940e81271b9c15c87350d1e403c3d685b1220501b6083811880d71b8c526806d13b618ec03583e3118628744238817110e28aa036c06b25c60f8a035c33500d6287427389db220e1f4c3d7969b145501ae31e81a080d321941f0406781da44d441e880080cb5174567405780ae019443d812680cb019402b8069159225c403386c880d301943dd80570d921abc8f9890c80cf1abc4c740658f760324033894f23e6241c4618067110a1f6c4b288270f5e01a4036806504320b24346850880cf032444287db104e1ebc3c2806900da019c035926d028a08640a8809301324a541678259064a23ac0839531011e4dfc954902b1aa9024e10c88c3087e1eec3d7884b00ae0b24049809b0d1658a430b85b682a301b4034882724da1eec3c2806712a647cc94a890125c6237a0a2c06d00d2209c93687bb00ae0514543895325c647cc4804145828a019603290bb013105160328363087e230c049808f103e0cb4b228f5d24450326064806d00d2209c4b6926d088e1eec0a882190289054602b8a87132a4b8c04d414580ae185c3d782c90d0e0af2064c7ff0192111c0a289791592081a0a2c0570c2e500a032c05700ca049a064c06d00ce18fc95640938f761e14034806723e6024a04dd1f31225026641387bb00d201b404d91f30131026e3dd91f3120d0266936890e81274a5446d406580ca024c31d96c700ad024e43d87bb23e65844489406580ca015c564952312820cbc80086410c861672032c06510f61eec04c406580ae185c36286af1251015e034806d00ae1e0c83e90f10126019404d91f31592243a02bc09b00ae01a40338145019223ac94a8964828b015c0a2806900ce054446e40c980ae01a403380c902e6161c0e888be8193238c2cf88ac812749b428484d312c5019604d805700d201b40338065134223ec2f2897880cb05bc03280930136028c4c8806900da019c2f240658126026c0a2806900da019c032892b0bca051449240658126026c86380650366258c03281b300d201b4035926d09a220bc83e82890f1a05ecb7a80c880cb0194391809b00d2019c4b281c90a5a254c31e83d28393026c03286a72526243c08885c0836701a403684d300ce01ac14495e122162094197864103a23e041f540c980d2019c94a80650192253a0bdc3251219024e02b816f11de026c02b88eb02f620b4049417b80d201b428588e88127015c032809b11d601a403687c101260c9406488df11c641fc478416f8136015c0a2806900da05bc46e88fb11d6312441787db0f86024c15f892f065e4254456416f828a026c034806d00ce05bc4d0894103aa2094269898e82df026c0a2816f24f21e0c3c587d909e607541cc416f81360514034806d00ce24ac624882f0f1a054204dc09b02f605144a081c902de26c493c878712f2205c08890a3131d05be0b7809b123a0c940d9806482f705bc020826d039205bc0a2817b11fe241c93c81110f0e205c2cc417b80ca1c74353817a839305bc04d80650d4e015c47d88db0e3a05ee19292932aa21444a6d416f80ae1b9c0b791f30f86238c37591f30f7a205c02b806900d6517c474906d0b6223c20b7c16f00d2019c0bd80410392) (q (ReplayFast.packedGroup 6 0x20c0449523057e447c950975d029e250a111d0491d36168c682421d8ba6168cbae412da7fe100413b4081806e2eec4b782a9013202045138ac915be2d241a88a8e8103289c05180371776020404c82af2b2a1f5c3ec873b108222d40964081806e02045dd412d96fe00dc5dd8ac92c1a2b7c5a48a8e810342848758311057500de09680370102004444a821d014605cc5478bb90c0e1ab41579112843b225401b8ac9043a53b452e421d824e21ec3d78895006e04b4373969b15561ab418d41b38f5e1112096c12d0576185c093887b109620540d9821d077a137c3448f72843b004404081730146049c441884111021cec43d8617006e18ec2578365264e15c41ab81d514b106ce0938883108204b415d81b30022020401b80a302e652ec54741b3824e21ec41387bb0f5e00dc32785a324ee0444564863321fa2974124842d2206477410c832f150e1c6c4e58533244e0d12096c12710f600dc10e8a8704322b2409686e9067504b6093887b28ea04b40d9421d824e21ec1fa86fb13960c8c372805910850496162978c81af085c1349326806f2b2401b8011024e22143ed88810e7621ec30b812502e6087406b8ade843b1ebc8818a79213104960088081006e049410c853124ee041c196808f2c36207a0c8c61727a10496093887b0f5e0644093887b0f5e185c164832d011e09b201bc12710f61ebc0928219006e4a3a096c617025904961c08081024a1b9c093887b10865464a1341258022085c19693e1043a0f4c153846d024a3d3c56a421d824e21f430b821d14ea4e2a10ecad515a656c496a4125824e22143ed88831082220439d861708da2adc56a95b10cea049439c836d224a0874111867d076e19e4241828f034e042426b446d824e220439d86171ed50e06040812711021cec43d87af0c2e028c1c086e50dce1a1c56e890915a20b247b58219054e0f4e19682710afa09e21c0c12710f6210c31e863b16fd0d9631d86bf270e028c257856e8103020419683510a5e4d9a1a8cac922f201041b28b7c8103185c093887b1592020454382190f5e440c284812d8c7a04b2155ce7f1ae20a644e64081a4922df404384bd03f600440208127110a1f6c43d88150c2e1b0c1a8832f0f620aac25e871f200a020427c42ab80821c7c30b801124922df425e80870d7e049c43d8815110a1f6c0fd9179015640fc1cf8351065e1c5438b862d0c521ec40568b4d04ea0aac37a805300462dbc957435187620e040e693a306a10e061d884bd06a20d9c15395d686a305cc97c84de869b13e4af942978a5e4062089c11320d908ae1e481e987a61d4a0d9d32715a90486b628121069a0ca4390838d0d7e4cd47a24121831a187c7bd8655267a11b432b8655267a06f459f86bf07020e143908121265245c47bb85410066014c97495b88243195c32a933d037a2cfc1c0838504f103b65ec80ed014503c638b84a30e2900567bb80a68023004486c834d002a4d247e2917919b50056008832b266a004499e80f103c63dec0f4801521b206cc3618cc50cb24dfc30f80a7098e0a5c8b8916f085641a4adc40f180223dec99e834d21b21afc19581b30e424cfc11581211b9e070c7ef80a71eee4464135851080235b14361861f00220d442439611267a06ccac081c70d7e1c841a68e77088e14cc71886170d860d8c1948391023613dc0788e751c523b94131890b1b2d121eb62808086a3049c43d961103661bec00883f506461b9419dca8704321ebc4218037a20656c2008cf7b2d8a4fb401b8011150e0a1c14bd171278247dcadc4287892e465a008c0372d8a1b0c008832927da0a1c1c28cb9233a188a143c0370652514c1439031092e0384a458cff19f50a1e01b96c527da0aec361933d1a4a15ec27d4065aa42121a01bc65500ca1c84194933719b600da032c0652d8a4fb415d86c325e645e427e40658e420ca40328121852e5802032c49702420ca4b9d935900c907be1d1954480cb4cf41a6872100ca0e42090c34d22f207bc99b80c081e3185c7e38e751d4a592c7b080f1042e048414384cb0efd0a067268e32836701043618617050214a483084f703663392140cf7b069a0ca4140933d0aaa154c02086c30e422a1c8b8932919b60e44032916f09ee2d8c324848e8637016493e42818a560cac99e85550aa60a04390933728ca55ec1a8871485034cf439081e9056608ac388852b00824dc434986310ec24d4213bce13081238620fbc3251f0e480c69c81f706aa0c6a11acbcf174628d40bdc10f041905ce58a8099112a2c6206bc63b1e824f5c33e4099962a0264533820c8133026458b80d72bfa05ec0b98ab90a62023c23c82591eee09da0bdcb0701322c5c06b95fd014612ac31e8b0f0a8e550458d40d78ab22bfa04ccb1501322c6c5648548813316f437d80d7013205ea06bc6b10c86216497f40998c8617ec31d80d7013219ca06bc6430bf618ec06b86750133026443240d7890206d435886430bf618ec14080d7093e1f3419d855b0f6608d42e588570133212c04c4235846a440a2adc6b10c8617ec2cd884f10aa51dc920455980c227da2a4cab9057226322a3c54516be05cc55c454594ce083458a45118e2e39dc69d450f86be39bc5f7450b9e923d0a284cad12922295a096c6c70cf61a1c876405780ae04b2279c05722ad13a602b930489af) (ReplayFast.packedGroup 6 0x1aa01fc03f00fa107c039403f805200543538627007d01f60148c67002a08fc64d40738052005401fcca1007708fc634402980e600fc2fc80290d261a440978151007601f42f996b703c101f6247803e807700fc097803b0bf201f42134151a6a617e400a86930d221bb435396ad040e544c2f9849705ae08c417e939109da030209fc5f3091d01f609186a70c2e01ac09a8137027e01f408d413f8d4e305c2c484f680fb185c9a985f90de61a4c34886970d4e5adc88c85f305f203d41b98ab12e56125c03e91c4825f00fc01d80150826091464d403f807600fc20a841319c900fe01d83f500521bcc37a86ed025e109c09f8bfb007e311c16e8015019f033c650413f802a3284b5b80cf8472321a01fc0151942033c66b81352c7e1d04b238ced0aee00fa097c03b07ea00a400a86930d221a5c37a86ed0d4e107c9948f770c3e16f4097812305fa446409f815109860e442fb89af06920d2c21990d322d10546348869706ee57fc567413f99a630bc09a977719c504be014803b083e311400a82dd190208e464d403b875a5bac01d80a1892602168b8905a80e7014c00a86f522e208941e8846b0a8100a635380171972189c20f8cb2802f00541228c8c802b021400a801701c6124c2628085002a4124379936904c6065a00bc015010a4124379801700524da200bc017002a0f240394085802a5bac00a86a71dc600541d686a7080213e46694073802a0eb435384f91992101c672403b83b610041374029a2ea11c200bd6eb002b005400b8073005201bc99940399b56085a00ac6f30d221a5c37a86ed0d4e00e406f803b02360164158838506f212dc17882f314820a4c8b68131005a0054003823280b3037c8a6403b807204fc01d816501be1a9c89082fd03f245f465e8059181a09aca538237222a000202cc6a705fa32cc2b183f5082e107c20e857b2cda32bc0428ca480771a9c1c28382807300ec09f80a102ca17e41fa82a70d221a5c353805905fa0d8c1ba815118a2318c0d3812f048e366c113803905f20dec60d412f98a204bc2ad4151827e00ec35380a100b20bf412a81510d4e0bf411086a717a22eec9f3961115e9095635380a100b20bf4053815126be4aa462c837b026e31120a8c16507ea1a9c03580a726be023c60740598d4e300402c806b18c2088451986af0635028637986f504d659e202cc25502a100ee08d813f0bf20fd415386a700b2089c050803b273e0884123403b8d4e01ac11382a70de61bd43768c17096e5cbc16e8363048e304c110803b27f6524451340a182361bcc37a86ed0142305c25b813703c30b7460940a1826a04e42368c5480b3046c09f85f907ea1bcc37a86ed0d4e028403583e90ac6106c02c8c17096e30a4066803d00c60bf43a3836306ea1e540f081a7184d016601b82a70de61a4c34886ed28de049c440873b00b24b9433c86412aca12942f7859687d31a9c035803702361a4437a84f7196630bc9cf946f05fa0dd49c0904307d5028608d86a707d2028427b8c59027230ba1f4c6910d2e1a9c726913905f9028609f86f30dda046c0508597082e164c35381c702a20bf41f484a319b50fa634986910d4e4fe2050c13f0de61a4c34886ed0d4e107c2c88da9038e0284973437b8de61bd492392ce84ab315437986f50dda127c09c81bf096e03cc12a415198aa1bcc37a86ed093e04e488084b6807f1a9c01f413f8d4e054489e837b027d0e0e0f6973282a304fc1bd8151027e154c35383f50d221a5c37a82fd06ea185c0938c5b10f61ebc2438c4705f20e0c09b916d01660fa4ad3448785ba04c46438f77046e31a20a8c13f006e0fd415386f30dea1bb489082b106f60dd430b81271986316c440873b02a2046c5fd939f28de0e0c0e38ced0dfa52221c1c383188d0546093887b0f5e185c62d91210de61bd43768151090e56f40df8c47026e0e0c0594487a24200540a48fde86f7185c65c42b1817a02ec348869706f504fe3488697056202ec05e9121027e0dee1c283792f220bca097cc510de61bd409c8509183606fc0978254827f0ac424391210d4e01ac37a86ed027e0e3c0e2849e827f1a9c03596ad22421a5c1ba813f2db2090c288413f8d4e4704035810f0de61a4437a869505ba06fc0e3812f208656f428f95730236025460a813f06f5121e353806b0de61bd43768c5b026e311c0df812f2b7a046c5208bfa85631a9c2a986f30dda0ac406082b5099643641f496ad0a92121c67685470b26180a1f4c6f30dda1a9c1f49513092e5494abe44cb8d4e01ac37986910d2e1bd4376838506f232e48e0810f096e5a9c17942b18d4e0a4c15882fd0995154e15985528ab7142409c91011835154e06f80a90d4e0bf465c85530ab3185c03545538d4e0bf462a8139093e4404b9740958d4e025226ec3bf09b9121e05e80ad017e1a4c05084868a931a4cb7845478d261a4434b869508824612288c509186e314409a96b7182d142609c81371826119461c449f893e30fa123c06b048e049a27ec137182d13ee1038c1689af1a9c62382071825132e3488697229505a60b48078893f04dc62a448f8d4e5ab2243ce5d0c6111b616e8c3687a70cd48b943b78a724872033c53700cd0e06216864124a90c3e083830e86cb075c14d9406857750148db87d285532c0414d87d284ef5874b7f88a484db))))) (q (q (q (ReplayFast.packedGroup 6 0x23c2d68aeb08f25d5c12c95231eee093c8b29121052a0ad490891fd25b64ee45a28e7b2e864804721401b855e407c0d080948023024c00895a3023e006c09388850fb621ec3d78617164a0abc1b3832f2a4652bc575833522060a2c10c8351024a1dc4165411f84423d3c00d4011ac22005400d811f024e21ec425801105161b8c0498f9327021a24b07821702aa5ca40c88ad2823f047cb088aea823f006c008828b0c2e006c049910d214e588443d810704321eec08c8771264d006e5f0822100362e345f0813f0776047a09fc01b171a2f8431f83230dc653dc3db82c90d16464c1df8bac823f1834827401b97c206cc30788650c76047c3718093003629ec96d8219094a19cc04582530f3e041c32d401b8762006c4ac8aee8037024c00d808f19f104be19381e32945022e320864307c5006e049832710ca18ec08f8531025e006c00c93b9258a022c6878053094a0c5c0a584770ce63974320864304b60f8a097c8650c762674049808f04b25d5c6ec82a716b219d49508641202d0496187830a823f2eb419183f50b662f82067c4a90759024e0498a3d01260f8414580b78dc6033a04cc3bd07590256ba58aea8127025408f8092812b024c05b809300c20c8c08585f4812701841d68099025e57f4191809501262a7c5358aa10c761ac4321812514b60cd48164125825e024c04c8061075a0c8cafe8aa1153e17ec39186e3013a2a143668a8c8127025404c8061075a1c8c1918563027e0d0c0498b2504ee18f4575809d1715024e030813f02160c8c371809303a257240928aea8127018419186e3012504fe31d809900c20eb419186e30d76395c2fc9028825f018419186e3012a2a8c59481d1021657245778be10c7604960e89173268a5c7a08fd519175102de3e592771519026604c8095016e29ac55d85450222241458e40b7813202dc0928a5b023e2a5c15796ce823f026405b8125023e0a2a092c125025e0c8c25782af1ba504be0ea8aeb24de2f12092c3e115e25c2a05bc099012a2c8c10b8bd92e8e02da04ccac905161b8c04c970b153d026600a8ac905161b8c04a82bf013224b4a91832f06aa4a84b7e8ffb164a006401791b724e22274a228b268133548c00a809917b218ec564899305160afc197835525425bf47fd8019005e49c45ed86b1216d026656480151b6a0c940ea828b0dc60afca9192a104b20cbc1aa836b240a45ac7fd8d19003200bc9388bde812702540498098823f0f8454f409d802a060a04ac11f013a0254093887b00222a24145411f813a0d1404a40d9853620f204ec09d02360d0417d818d15e2155c06787cb1c025c2c73e40cfae1628f204ec0b9075a0d0403083eb1446274c2728a3c812b2f845518bad00fb044410640738b5600b412e82c5024a0e1ca68403b850a2ab2014d43b0145005e25091d2802b01f401d8017005201cc04a80150dea43fc00d827522e23ddc2de86a72de6091411c8c7f190e00046378627013a119417e8c1d027204d46408c531876107420b8377228a31e463d8c77190a11fc3cc81b5234902761fa8c870b7a027463c96df0e821f9c3cc8c7b0baa19a4644409da3665b9c8b78c7b18fa023c8b1811f0fe2033c60e409580fa005400b803b00521a9c64c8c8b18e208f46508627013a025464940cf8e9258fa04ec5bd002a027464a879906fe1fba04ec015019d01f600b8029002a1a9c03e820b04ce0894029809d193231c46058c93047a48f42028ca12d820eb464a80cf882e326a04ec07d0416089402982670076005c01486a7048a08e463f8c0718f2321c91e86272d8231ec33485d5082e33a203ec01700e701cc11f823918b901ce00a8c5f046e31c201dc017002a1a9c30f96ad019d005e00a86a7002e187cb569317194200ec00a86f5041243fa00bc07d00e6005c01485dd0bd2337c3348cee80fb01cc00b802900fa334466b85d70cd2336203ec073002e00a403e85d72dee0eb421287a5007501f603985bd00521a4c34886a70bda189c1fa807d013a036466787990fd21d3491e823f1822126c63640d98cd201ca04ec0152de63384663828309e632bc16b82dd197e06c4621407d8f4a01f411f8c6480fb19a411f8c6c80e7005c2de8029002a328464c85dd0bae034464a8ca307fe01cc6058c8d05ae0b746488c3d051e06c4279889b00fa324a039c0151942326403986f500ee09e204ac41d193501ce00a86a70f4a126c64984a71815005e00a82450052326420483ad0bf2199465185e9085201cc00b407dadce325a039c6a70cd600545ff807305fa13dc30b82d71f8a4704a2b809480e71a9c2ac403f8bf60362014c07d007e1a9c76e803f26a617e401480150d261a4434b86f50dda1a9c34a8413083204bc04e8151092e0a8409f827904e2037410880c12d9218b412c9185075e065c0d384b90b12076c1c8807302c6072c5438d0708b613ea0e5c6f306f6245a039c0150dea09e49a98073039602240a4803283b7005437a802904e204bc1508259007e4d4c24b827901ba030412486f3065e46ac0e08073122e041c24282d7093d01ce2fc86a7150e341c103807309ad069e3539092832f00541228c9e82a3104c01f85f90d261a4435385ed2d5902762bb8413007e17e409f96c9092a1bcc34a930d013a155a09fc48f007d04be01f85f90d261a4409f407389fa) (ReplayFast.packedGroup 6 0x103431a80eb0b464322097c81b2a2d045e57a93e717a10436373810f2649022ea4d8af480cf0ac429889b700ce023c008812f02a6045c9a88fdf01820df421b88f480cf2eec0868067155900ee1b184ff02ca00ec57a832504b201cc045974b2322092caad426584ca5d2c37191070fb658644618b9684cb0d8c57a945b04ca0d8ca2d910684cb1b9c3e887db1ffe587455885a304ca10fca7086ea84cb2f4435987010c8218c2125c6b317a100ee37d82ff007508aea608bd0845329340878bba83f7150413c93b91eee4d6a0f4c3252a62235a096c52d03f1038e11490a10c4d032e27880b6810b3e6c7ca85011d19005e00b80cb010a40cc91680410e46038c841941905ae15d48b8812d1246065c31082651c1618d2071c085245a038c327862081c7005c065932901c6195c82640e381c6021400b849721421adc3918efb0b221bdc99681e9097e56320f4c085245a5afc31040e3810a005c065857f0b0a4ca4507401781c60214065922d22e204b400b9418825b1c8c24440e3810a02840658053044a010435b836a81431cc421183ac810b032c04285890b021c8c0e5815d09e215dc0509419092e0eb40fd812d0dae4f8c0f484c501c60c1a0f4c1e9010907ee1e481e9a492513a0aec32d2cf104b635b80850aee3bec065906f05ae13c405083ad025a4e7c30688af02361adc2bb8efb20de0b642c484f1075a142c6d6838524b60e6c1d282391ef104b608d80cb09e2021405083ad025a38441fd8e18825b4d4c35b80850aee3bec278944f20de0b5c08d935324b60e9472a4085819613c409694431de60212096c0cb09e20eb4391812d039614b4115412d8196010435b836b09e20eb40f483c900a63bfca6540cb8e46032c13880a901be038c06d82df09e20574296824726d207ec12596d3023613c41d686190c423bfc09681311b5a0e120aec2df09e2032c13880db01c6037c05680a90d6e0deca2191cd20920a0c82d91f5005e52c40ae852f2e850576020815d06fe1b5c155437f8c9e0e8a1bdc2df09e20eb4065827101c608aa16fc0cb04e2036c07180df015a02a4052840b0d6e1c8c532900521d21bdc16f83e52e2e0dfc9748423231a4e9c1bd437f805e41541bdd6b5026236a469189d7018e276216fc723200a0b7ca2191cd07210b7e1d690e90e46401402080110dca1cc483596a12d6a04c46968da9139a273c44889d084e3032c205827121420ad2138c0cb04e21bdc2b993e128320b7c05e8e3885bf1bdc9f0840b0d6e33ec89080c084e3102c0d782b48497098412e40cb8d6e09c413980cb04962b14a1782712bb21adc13980cb04960b7c77d93b3075e2d54838944f0989092e020855108a1032e1bd84bf019648b4819824b0c421c8c17e82d10f610dee065827106f6092c139839106fd092e0658271097a0dec0fd40cb84e20e0c27883ad04e209cc02080110d6e0e1c2c4857b03d63beca0c824b0c5a032c8378757280259d42808fa907fe3e721c3c27100821adc07285771df60ea436b838687535afc29d94711ded0e1e83782d71dd10e0e25e95d7112623f2138c3830dee14b42978271070e0ea408d93170082004437284352e164e7a1d7c0c11696572a1d4d5fd1de60f244d18391abfa0eb4916804108ce1cc21c3c3830a5a16041c384f1075a1adc391966904550e1e1c185732d7d0e1627883dd273d0e0ea178383010e2df21c1c383136613c435b8723070e115c1c885930a9e0f241d681e928861adc141838527de1b5c2ee8ef687471c8c9f743858d6e0e142ea97371dd10e46090950c870f13c42bb80dd2ca613121c2c3ad0c4259a43a943838e460a5ca17872321420e0c06e8b7c870750a42cb437b8e460dec1d683e504e60dfe98b8ef086f70fd41bd854f239a40cc1bf85a30c9e420c16b94c886ff48b41fa862086f746eca0c4289963e0a24b858b1e80db440c84c821900d90de649d801086ef57f411a41ef8082004200ac01503dd0a5e00a829686eb00542a54373802a40621b8c0152d090dae00a95a486a300549664349802a21721a2c01525d50d0e00a8d1e86470054938431b802a4dc2187c0152b750c2e00a894485fb0054aaf42f1802a4eba170c01520a50b5600a82e08047005401142cb802a4672146c01505190b1600a8ed88563005480a428f802a42f2145c01505a90a1600a837085070054753427f802a17aa13ac0151b8d09be00a8d9e84c70054904425d802a46b212dc0152a05095600a9622848f005480d4227802a47ba109c01525bd083e00a9634841700545b54207802a4a4a0fcc01520bd078e00a821283c300541d441db802a16920e5c015239d06d600a83a2835f005483041a7802a083a0cbc0150df1064600a86a4831b2ab4ab4969515e9060e28295530ad505ee1698f4682c73f6491141559b6a548c12c827d158652a20a8d369092655aa04ac5290021018600a960e803706bc1d6401180220eb404a80611479004600883f501fa0c8a008c01b00222c945e28a3d17524f9c1a08aea827f13c4a6341258c76047e30781b3055e4e12073c26d19f1006e00d8095812a05ec0aa40b780c20eb204ac0b705160f8451e4093866a0f0200dc01b002226cc049401b8022024c00d960d0e3a039c5c5827f178a52bc448808080370054049832d132e004435d8363051657c400d87710a62)) (q (ReplayFast.packedGroup 6 0x127c2c0834b06ea0bec45783c9044613ba24fc061297a0dd224ac06106ea1c9c17d8708891f3ebc2808e90891b088401d431f864e054c18f448987fe3ec21a6c34d04b614d413243f5812a10fc22b43c387ea0f0a1fdc3f50961018e1fa8062875b0fec1d643ff87fe0eb2202c4050759102620483ac880310041d644878c120eb2201c40307590fe61fc83ac880f101c1d6446d895e0eb21ebc3d7075911ae30c83ac88cf13fc2b0445f89fe136a0afc4ff02bd116e27f90b482c313fc0b040118a3e004222bc5210021114e291801088a31494008443f887e0042220c441002105360a680108887146c008443d8a2a004221dc443002110de2aa8010886b143400844338a2e00420acc1590021054e0a980108863136400844278a560042211c527002108768fd821c8843186c2184251857e094213ed7410101039e6da80e684db36d413e406f80de09b220dc71d0919050e8fd8142882b005c5af4411873a1042040c081177907e619381f884df09bc1a1440dab4e1cb2128d66f04a10ff608d8c2486a30b0c1a843e98b5210f21f1d7071ea50f8631d803a87bb4a5c9a294e8877b18341d64093812606321ddc11b03ea3b049cf8dc4877315a46d68139048636721dac42107fa0eb2163c23d1b9907e616392d882eb0cbc15f831f0dd6407c09e878d03f20d9c0ba43af8f761ebc881894d23b90e8ea3c83ac820b0aac1d181830736094c31f944080cf04144a140138026019a01dc01300750eae009845e80d7004c03543a980262ac21d2c01325150e8e00995c08737004ca79439180261cca1c3c0132add0e0e009957286ff004ca70437d802650721bdc0132a010dd60098a4086d7004cb86436780265cf21a7c0132a4d0d36009953c868f004c4e2433b80262e9218dc01315d10c560098bca860f004c56042ff80262cba17bc01317010b7e0098b86858b004c5c842ad80262cea155c013173d0a960098afa84cb004c5eb425b80262fca129c0131785087e0098ad68437004c57141f9802629c20c6c01314c1060e0098ab482e3004c5494127908e222c83b90f100d9042618a94b6806f58540084015857e0642009c037002a00dc132832700265844b8792e304b2039c13695311eee5d5ca4190c922ca488c17b93b929fd03b69a6963681af114c00140d3a4962a6a032c5a304a6599c32982a48027004c01b82bf002b185c44a8bdd068d004e0098015025a185c36180650c4e0d32032c037112a47ec2d186c10c2e0194af8834680cb05c40c640158b461b0400a804183225d7420681090755005644a80130b461b040c884cd024e21ec01b80ed17ba005400894370492185c44a803717ba4e84ad8812710fa185c44a86c3213a588483d804116110056093887b0f76185c2d1852703f24e8400a86330c8256c40699576802b149c0fc82492b620ae451d95768027168c3608191099a049c43d8015006e060c03281090026035a084c325081a096412d40138b461b040c884cd024e21ec40a87af10f2185c2de889501da1aac29c8ba115ce2e1427084df043e1cd40849621076a004a076c037112a2f7440a87af0b7a2ef45cc8af717a6138426f82b9043e1abc0849103076a21c4009c21b0b42004a032c015024e168c3608191099a00dc0c184d901da146c28992a110f6035c44a92a117ba220c42088791ffe21ec2b581cd00ca505c32097591fd20cec1968d1081db220c42088791ffe225407641839106210443c8fff10f6209c44a80111cfa140c21680eda4aa1904a0b8bed00cb461c5cc40158b461b040c884cd024e220c420887b104e225401b8265065a14c4047801500ca004473e80ed2082060a032c015000e47ec2d18171087e4d1c0c682572e760192132c895006e185c9f986e3068d02ae2d1971b015602ec12994ac84bb5d5c852952283b7076c191425788ea10ec238422b84b258440f4418d9fda0b120b8c25719f904be3348f6c822f0c6c00840a78a3a004204dc2ad12ed022e1dc83ac80cf526c57140418432029c110803b825e00ecb088b348077019c0208bf901162ab40b8801100765382033c06700822fe4ba5817104560042045c0672e9601045fc8bd10d6605c4857908d114a1f6c1b382a700ce26dc136975680cf01040b8836317f22bd4a8f82b917a242bc359919f211a0a9c44e88a50f5e1eecb7f910314762ab410c8249225101065e8812f00820044035825d03fa2eea020c06700822fac0358aad0216026c59a81d1031a2d04998404180d6019c556810b01362cd40e88041022e00441a786e501162bd2033c26500d60ae4033801111ca2eea132cac915e9051639080c98a620cac0cb409b819226dc04d40c98e421bec57a80c917d6051415582650021032657a82b90dce03240338375155a5384b908bba81932bd43908011019209965568bbb0d7e0b9a064caf50dce1c841238b970d7e03243208db7293d05c61328bf8811745ccaa3832f17ca05c2033c067011604ba114c1a70449022eaaa8bf880cf019c1328b3480cf022c097852b035e2fe41558beb00ce2932045c06b29c22eec08792e30115045e5268bbb0452045c12ec8c329c108a65568a4d002208a457a94e1064a33cc296825d166a00ec5fc422997762ab408593e4825f2bd41149099025e1ed2155c36300c22cd2138cde30021092e0a782590612) (q (ReplayFast.packedGroup 6 0x1b8c37587b702a101ae087806a824f0cd437186eb07a61edc3e1900a822700ec00f811306fa5c2a089c12700765c2c01d801f0226086a093c3e10dce049a0b0c43f08e9044e372843f063643f4b1483a90762044a0acd09121350556081845e828b440c0a782ce8283051403440d1959200ec035814101a20c6c087949c82830cec068c06b0076034408cc63b03f9034606884f700d61afc051863b02320dd408d839102e2526c6188dc526da086cac981f4823318ec034801f04361b9ca4d8dab1272041c10c90f102310346034871f048e01a4096811b06ea05040aa806b0e3e01a429684b90b2614cc0f7834f040e0b2c1b5958904360c1c0e880d11b85055605b806a82831c7c0348141048e13e4034852d0d7e0dd408d849f02aa40c470f83ff0812101470a8e29082238320aac71f1df636ec0dd836e82830734035815506ea05042bd8159279e205c0f786e5230600ea0acc1ef0e3e05c4b4a94db04350556034871f048d050638f80690a5a12e42c68533039a07bc03583750236387c0aa80d18ac6111c9f393cf17fa204c40e847d20fa1dd43c69713027603441fd880b0ef21d340a0886b02ed05561f0871f00d20554a4d809d0435055638f8069048e0dd20a8c445007504d60f5974280d301a4075c6e72e1600ea034cac9043e0dfc03496c3102e086c26880eb042e1c7c14b814f09c600ea075c21b00d2087c01d86e5077e03ac42d9663075101a6564803b03de0dfc10f8217070601a40d78427029e0832034c221060e4c640344129887600ca078d23501e25d32082ce3f026a374207dd0ff041247c207ac3c920924df41ce825681633e8c74785011f3902b60a884c0810f08d429f921280ff10042444073880637da037d70b0501013e564803e8093025419f403f803e0afc950803f19f201bc07a804f009101be01f975704b20c94a988cf90432548c15f92a129aa00ec00f806f05b645948fe8129002a168cb568f7702c210fc082837f0dc616d2037c03f2eae0964192953100de44741d5406f807e33e410c9757057e4a84192825929aa548c01d801f01f60bb49fa804900a6093c125837f0082168c30f96ad197616d201fc2bf25420964192953129aa548c058801f00ee00fc0378019011a013403f93f506fe447c0aa960724ae110434f82a70c6a029c24b96b503ee05d465b8ca718ae32c48918cac80df007c01f82bf2542096419295310162012408180fb03b60c64a414049857e4a8412c83252a62535405889430612520c09481da807f0afc950952304b202c400f82db007e03d425480490616110c184403f857e4a8412c83252a6202c400f8073003200bc0ac803f012202b4037403f816201cc01782bf2542040c00c832302b2548c09e832f04b20c94a9894d5003e021c88f8155087218d424b84a1007e14b41a7834d0a0a20a441688171146561c12982650696428a01fc0b10646065c23883cf0e520b6401d803f0b16187cad0403f8b1e1074035803f1b5901ce12c801f064a07a40398dd929d507a615f82592a460b6c0208943009607a212dc81107f5092e04a843f08e108767508ff10a023faa0fccf97075a3e7a0c2c7db2b29053e0c681110435052e1a78d0a80570f840a5852f084e1b940a7818503f200ac22682fe8057109c29786e5029e052c0c281f9067a007c015821d089a085a10ec6e5060212349ba402b8dca1bdc01583c1054907e60a7801f084e086c0b98253066a00aa0c2c52f084e1b9437587db10de1cec37786bf030a07e40b980a30ada441a0fcc52f084e1b940a58185111641f40a79227085a43f40fc82ff070e50ca0fcc6e50899061629784270dca222c83e814f0296061425580a2830b489c224954e8297109c37286eb0f6e007c298821f117200ea015d00300561b944458fff200619fc0a5414f829e14bc2138531030a0b1429a82de830b18f437785330d7e1c5c197852f084e1b9400f86f7030a14d417f83c1042d061621386e5003e1bdc18d83c10511053e297834d084d052e45b83810e09050e213801081d70efc1904083893a24da037c93723f9007e564832701060184297801f2f16054c0a7952302120c4c12580eb06a601bcbab911d258a250ca4186c103b60bc422f40eb803e061467c40838106109c0a9832704b2538c1b9831d00ea11042e9872881075e2c041813d01d600ec1a68315235e442c7dc83a881d700ec075814301061b8caa54143827a020c624842d2c22092a075c13d01060a1415f853705ee4bb441688a3074a1b042d18040810703ac21380830e520dca041c08329e103ae372808300760a14155863f01d60c9c12c92a1063a0adc197821d26ea0ab410c94e5203d020e14280eb0296054c12c85a302865d7431b8083126e45c467c40eb80760a14155863f0752166c12d8347095e1844075886510960e6c7b940eb84b207e43398f6b0c820a9c0758acc850b0964047853105624dfc394828507c512be255825a891f123c7d444a9864a534c83280f527e9129e4ec8a4529d228020b0d3f52e7e058224fc11b09f237fa24aca0714250fe61fc8e0288070eb46fc43f987f237dc85c84011bf10fe620183f91bfa574c6fc434b8222060a111c061044602e41ba4223844601841ba90a10b0652f2111c06106ea1c9c17d822306520e3a111c06106ea1254850812d0566) (ReplayFast.packedGroup 6 0x33c5168061139e0174051834102ae0faa067c01326ee004c05b80b90bf2034c19480ce81a7083404040cf8026028c02e8061023601ec03387250a7238048cc8dbf07260e3c0e982a7065e2a44547863b1ea90176009807b00ce0174069823514422e9c194834115b642643d68fff016e02e406740d380ba0184510810b15150176030805d021e059a02ec06700ba28e407e8a3280bb004c06980b900ce01841fe811b21420ca49bb85f9083e105c20e8dfd1bf237dc02e930924be0e5c3f480030fc204546e88221047e433c81d83c2822b004c030811b00f61c94a4b826b000208e46f440d3802601ec85084f5046a088c24380b7010a28ca067c01300c2046c03d80670e4a190ca228e05065e0e341c7905d2049021604c83cc80f7004c8dc806700c2584403d80cf025a0214af180d3022a11b478480130a723ebc8dc91d722e2478c0fc4115844604540514085825a5844033806101fa5574373808482bf019c030939f01fa51ba096c013019e46e4b08807b00c204b40af8f7723ae3be42028df682bf018408d8dd0825b004c9bc80611e1251340c040cf802646e4b08807b00ce01841108bdd02be061c0d4846d02e2033c0968ad5170a4f9c50c417180262f740b841a980264de4030811b0301061e0408adf151e42643db961916fe04b405181571741057e030812184424e7a042c06700c25c2caf1407b8026428403d858901c2018481884c909825d4c2498491297a11a404a815f0109045e030822302360fe203dc01300ce01848508363022e158c11185770b02046c6df8e01035204846fc807309164bdc001807b027a490c14c8da307d60d64275933b067228e203dc01300c2046c11190a125ee504c0018dbf019a15dc70081a90ac60d8c6d98e7f1c2e077c6d187910e9a01ec223906b24b604c2090ce01209247546fd802f074e3b2478b80a6822f004c260811708d252f208bc01302422dcc194811711e5048600987250e11045eba984c100c2118404a931d02be179c04240c99e0e0eb47824067830e004a030c06100ce0cac090853126ce39aa033c0130682019a00fc05b0c86007a033c01300c207340648067022e07ac371873d076606be07e8b7e822f019c06486e300c2073439e81af03ce004c1958725189a2852064c01300ce01840e680c907d61b9c39e83b3143d0326009806700c20734392811715ca0a6c41e972301922b6208bc06700c2073437381e900260ae439288e5022d019e03081ed042e1b9c03081ed00ce5c2c521406780261c94033811683d7004c392810f2566045a0f4c73d035e2e0a0f3c0130766509a033c05b27ca028a030c01300ce428403084f482ab05540a941a3892a3e5a033c01306561c940cb80130622019c00980b9084e5d34850832b0e4a4ddc20f841d082e46e41c7816523be47a40c9965f116200040d1846503d5068e00980b92e9a428420e836303ce3afca0d856501aa2d1c24080a32a361e5c1df825a80cf004c05c84272e9a0cac392839326ee0acc0f4933f23720e3c14a819508b209ac044948300ce34cc90d800108f607ac0d182371d55068e09c81a3019a08046f3404facae013a0f5d74d0126118a0f4c0130682004c18880130e4a0cac1c79247038246e418c80130d7608b40f4821308b507a60098725022d079e2fc841f03190776009841d083e587a0d7c3b3002506661ff8df8831b004c770910f0dae04dc7384183977e090c1634145828a29144a48a1a82f33c742038f128137102404d4177875a3f8a075c0eb02ee10242038fcf0a023a620bbc409080e3f52075c989080a087204dc40507fe3f32042c09b010901fe03f80eb1f49039e00980e70e4a0d0410b93e5022d039e59580e7042e526c19a84e704d105d60a98f8c81cf0afc59586e301ce1baca0f87db257d039e5958269011e039c12e821929f905be371811102ea2cac13b816f042e227445282bf0f5e1f6c95f82ce82eb004c1a08171842e523c9f28269012a52f20b7d445065e58740a8416dae5a4e220a8d523042d052e0a580130bf241bc307815105120d945d041518c1e053c0b981e7166d053e15781d71b0e501429c87d3053602020a5c60f01462f2459593e726860a6c0238217056e1f4c95f4145948a294429c82348127024cb208a48812714fc0494141855e2812089cf03047e3d8a075c4091f3d03460b9816f066102c60bc81f481370eb405840938a6e28c203bc6670e7d01ae067943280d30fcc050404f9c02440475f403fae9a3eba01dcf99075a3e82015c0bb211d007e35992912145004e075802b003e053c068801280575844015401f80560504075803b003e01ac10d403b803e004e1f0801306fa523a015c02b00760d9c1f0949b009e0c1a01dc03b00560f8401f837d00ee060c1b58092807701a4015807701361b94343843f21fa0ea40898eb10075044e03486e7031a08641ad409b959200ac1f086eb0f6e12340a2407780ee0f84088948f02221a1203bc04f005605c410d86e700ee094c15786e707c2407cb88832f01460b940a581ee80ef05cc015817107c205b2015c11300d205441f0825305560dec01f82a52936041c6d5810d055a0cb4015894b06660df437587db01360db40e6819f033201dc09e928d03fe00fc1be802b02ca0dcc126872900761ea42b1845d0f2a12b40ee415187c2)))) (q (q (ReplayFast.packedGroup 6 0x1d14031407780ba3272022c05d002600fc00495fd02be011409c8e23006a09146f791210abe38840658e1f0daa01dc09dc42706e5002602e8e23027609146f79121002600240af803f114e157a09dc01302760024299815f1c464d4c35b871d002e05a46f7836902cd05a609c8e23185a19b495a9161014504ee711803505ba08f46ef400982be01147118035001205a4712813b02e2384c2df860f17ed05c614583f28277004c711803f1c3e13c409d81678a861262004c013027200d4a5c816705a2106c004416982be388c812815682cf004c16c94b882bf0174711916502af09146f7407780ba07d45398dc2808b004c01f88a7008a04e471180771c4214e409d8dc30c1e01740738ec080ef017437d81390d66388c299802b234e0ad46f7866d00ed04e602e8e23007e04e42b1813b1b860a240eb860f146504ee02e82452d2237ba09cc60f179218141bb8012819714fc29a860f17d900fe01f801280b3017402c404581960114033863b151d011602280a3025b26cc00940cb81d20114051811500ba004c01a96fb0a5e1c8c0b982af01961b6443690e88197004c0658a26822b03a406740ef802617e472b83bc81d3017408f8172819f019c54740c580ce273a022c05d008a0cbc0b9887f117a2882022c05d0ac605cc06780c5039e07540ec80d1008a21fc5104045866a0cdc1f582bf1f1a04f40a985370a0e159c41e883b0f5e209c9d486ff0a0a49ac34680ef0ec6011416440c580ba05cc0628570819f01740b981d7100e031687c88448173017470440b1857e3e3409e932302a501c602e8288809701740584049846e090c7a6403f88d606047114035802601740678cb1022a00fc09e80351e12012c2fc861b0442112c05c8f69002e40cc1ef840b148610748c78a332b0a40ec024846e80973ec401a82431e1100d6009805d007e045401a95fd0c363ec49238f771cb644646fe82451ed209acb4897891ae500d601f92471cb6004c35d91711eee086401f813d00e2045406790bf0d460afc5b7825507d600d40258dfd10c235cc06280e903624c4c03140f380ba446a066c6bb002502e602e80cf149e112c5258f690c8643247d9403f807e0afc950803f8026017474880cd019e045405c86bb025a0b0c09c8f69028204ec01f813f086200acb3d828f1f5e00dc76880f314d200a46fe413f80260174161802d0d7608cc17a96492c7504ee00981150c363ec47bb82411e1104e602e80130d760b0c890912b05e60d44b1d80ff0526168c1a140cd80260174067811520de40cc0ee803d02723b4406680630e861d3409d8f690816463c0b48d728277004c08a906f0c3654ec11f952904123c2209cc01300ba0454837861b002e59ecb488f692a7608fc9878f0881730454096803f00ba045409680cf07d63a4405c8ed1022e5a5c5398139055e0cd47b482e91f1d04e602e89c902ae27f205cc05d022a04b4b3880b91f1d04b609f80128173033c1f5830301723d5a08bc32d084e56f205cc05d019e0fac1018f6902820cd4144805d019e02e40b989fd00ae198c8ae41159f5a13d406780b8807f033c049803e819f033c08b879b022a412475a81f8822b045476881170f363eb40c5812d0af60f542478456825b033c27a8fac822f045476881b9248e04c407f8fad022a3b4406784f50af6160c008848f20923bfc0fc4115819e04e48878dfd227e13bc88080bd2962416a067c05d019e3b4409c910f1bfa03cc88c91011e12448411f8f68819f004c02e811503721aec92396a70262008c0178fad09e207d4b19967b2d223da40678f9f082e0fcc2ef81e51f61033e009805d1f5a13c401781171f86033ca114117802600b408b411580ba004c3cd8fad09e259ecb4891df1ed2045408bc61b046654ea08ac01300ba3eb427896911ed209147d840cf80263ec483786ef084e14c436d974d0d723ebc2478087010616fc7d940bfa98e004a05cc013002e02fc6fe80b9298d02fe009811b0a5e52c43918247274e3e5c24a84f12bfa16348f680a08173004c02e84f10e4602e47b49121019e045406f824703e102e602e81412a7604b4122823f017e3ec47848117017104b6a9d8245047e3ec408b83c909de17741f8411780260174391809d048e0fac84f8a66819f004c08384f5019e04561e481a28217004c27a80cfa5520e1205cd3bf079207e2052c73d143d025e04c83bd2ddd01ee0de801300ba3d6c72380170e4607c423380a5087e5662033c05d002605cc08d8067014607d4068807b021630646df8dc50dae37241578b3d1ba61f4c335884280f701740b98b3d0fa606cc51340678026005c0338a2d01fa289a035c46b0c7a01aa033c0b700260174085817303a2005c08d95fd09e2531c03d809726d64bec25c8e4720564b046fa8066812f06bc5c1407b80ba042c0b981d10c7a019e02e8173280a08343e992b10101018602e81730366501a02ec01305f6057c009805d00c201ec0338097099e033c05b80b909c24f9c409881d1ffe1dd408a813b0682085c0e98a632b5a297a08ac01300c2046c08a8df9019e02dc05c805d00ce048c2758e0123320a6208ac0132142033c05b841726ed033e009805d012e133c270881d0f6e0d04059409780260174030811b00f642840678a29022a02e408b83d71bf2025c0958df7080a37f208ac01300ce) (q (ReplayFast.packedGroup 6 0x12ac4518fbd07862104132849d238a1f7c7b68f9109d215aa0a1ce5f248e441426684d30285017e01e83d908920f0c02f87de83930a3407d812b1f4607247dd80010b7e01a47de412b801a105c598812b081e0d347dd8fab006a3e6c377844908e22e645c7866b2a110a3611a8be901962fdc525883f177103ae075845684f70a4c9c14259907a07eeaca866f100d079e1a38dbe82eb3e340ba813d2661071e196808f03f5036606c909a830b4f3c582881d047e06120d7c339052504be04c904e81f713d40064073a2e2475c0398df723aa101401a40bf825e3ef205acf771ded02b60eb817280c7031c527400d817e003201dc42f1ecd003600681bd03ce018c06186ef016a03ecbb58035015a00ec5ea87a51e1503ee00681e701860c0c172803507fe404c1b540b5801a079c06185d51f4202d414683ff006902d600681e70bae2f52006c259001a3ed48d3802b06de05c4b048259234e00acb84923321ca071c16d400d801a02d411a82590a6632d407d81af17d22fc40d9965b04f503ee29c80f3ae162fda05ac25904ca2f54034c2bd2c9900360348fb7016a0964006826517a9003612c93170b8a0a8410a800c816b0ddc05a80f3019a018a079c6f1262e03cc98880fa86ef033403186f106f60fcc1bb917101e50dee18184932c110dde1f99171224d01a62fc806886eb14cc29f8423039e16421b7c02b25810dae2028f9886d30bd417782bf051101a606680688317062c7ba433992b20faa0c5c3ad0671058604a816082f3019c5484009801205e427a818a82ef05dc1b7427f85a609fa0c5c003006a002418a836906d6077475a80a10bba11942fc818a86d30024001837506ee0da405043778006002475a437582f2002427a4177880e05da1b7cfd708023f220bcc00900063ad401a800906de01e4001811b08ca05e41ba82431fad0dd605b92db09290dbe004800306de3ad405081cf023652c429783ed0b190dbe75a81cf08ca06f40ee85f9014217740c542838d460a0a1b4d4b107dd062e71e8368811705cc04c808b03150dae01a81d90092000c00494b11fde101c86d8fd286d300d478e80791e350d9e06196a904ea4a7c212414b80920dca02ec05d0295050602e814081a30174068436380ba235a1b0c05d094d005e02e83ba8027005c009435b8816004a1acc38500250d3e02e95a2869b3f0c009416380ba058a1a5c50f00250d1e02e8aa686830f7c00940438086004a186c30d00250cfe02e90b282130174084433d80ba4caa19dc05d0a790ce61cc8012866f0174b3d433380ba586a198c42100250cae02e83f700250ca620d8012864f0174225432387ca004a190c05d089d0c7602e838a835b01740d6424f80ba093a0d5c1ab00250c6e5f78012862b0174b7d431380ba59c2188c05d2b6d0c2e02e967e86130174b48430780ba463a181c05d22c90c06b06801285ff0174a3042fbad46004a17bc05d22410bc602e943485db0174b4b42e980ba4e5a172c05d2ec90b7eafb801285bb0174acb42dba3fe004a165c05d21a90b1e02e8478858b0174acf42b580ba5892159c05d2aed0ab602e938c8557017443b42a580ba299a149c05d1d810a2e20a801285130174b17428580ba44aa140c05d1c8d09f602e827c84ef0174941426b80ba55c2132c05d2191098eb5f801284bb01744fc425ba1d2004a12cd0330025095672b801284a70174b28424d80ba52d2122c05d2c650906b1d8012847b4dac009422d80ba58aa111d5fd0025087eae38012843b560c009421b80ba55fa107c05d2ae9082602e956c840750640094201aa5e004a0ffd2c7002507e6a5c801283ef017488e41f5a0de004a0f8d22d002507be9c9801283db017491141eb80ba46d20f4d0830025079e81c801283bf13c400941dd8db2004a0ecc6d30025074e38e8012839f1c8c00941bd8d72004a0d8c05d161906be02e8b2c8353017453741a380ba2ada0b9c05d02e5063602e8b0a83170174584418980ba29b20c3c05d06c1060602e8b2a82e3017415a416980ba07d20b3c05d13e9057e02e89fe82af01744e4415380ba27f209cc05d1409037e02e8a008197017459940c38c36004a03cc6d7002501a636f801280c71b74009405180ba2cda024c6d50025011602e8abc807f017455f4009800600fc004846500923bbc11e8f1c8013004c01f8009000600d402280510d760b7472b8e531f0604dc36a8ec7031606240cb4051802600fc00180350d760b4c0288063253e06d413f842922761b54123811a80c7004c01a8003007e011402886bb05ba0a4c21584250bc6083c02e800322320ad406f818d0486390409b8eae80a30a4c0314045807e0024001804505260144031d1df046501460018051065a046a028c03f00060024022803500ba004c35d82d3052644748c780510856109436a83e70bc609fc08d820f203a117ca1384272936066c0a983ea80a301749958051253e076a022cf8504865adc77e403f8026002400180350dae186c01f80451f0601748b2829304c608cc94f803100d1011600980350dae3d2a01fc003046e004c01a86d708ca3c6a004c013001200d4122823f1e3a1b5c78d400988ca000e00981811c46055c02e8013007e011438e80092daa57f435c815f1c464d4c1b4918f056a370c00180c3282601dc0b2832d082a01e49e3874f0a86) (ReplayFast.packedGroup 6 0x39a013c0cd0692005405e833f01cd001600080050015006601680cd0426597c1a84005801a077c16182df0c423ddc77f800506923bdc12082e1052a07b42774005801a077c77f8f7705be188400c802f004e041c06682310ba2177413784ef019203fc97a81ed0056393403184948003002c1a78001025a046a000c00d03be0b7c31080731ba20b7c00681df000a08dc18182f70002177401281990069008612383c8803f019c54a401187fe00ea005c00b07fa5c2c043400b81f6007c020800b019a0034061834d013e1bbc378826b0e5a0084008924705de0bcc118970307ce103c5b7939b009601540b89743020e01741f5942729350176005801f01860334020800d0022491c1799703069a1bc4396802104d60f9c5b7809f081e012c02e4055869a1bc437792c5011209e2025c13d069a1bc418481ad0096015410c90ff049201fca2f83ea80ff07949b740118016030c1a686f10dde010403f801103720b72008c00d0082002c061834d00fe02e400f8021019a09ac377875d05e60044b8183e716de4e6c686925480ff1bc437780cd2b7a02b416182f28043030c00680cd08265c0c1798277248e024a00fc00b00fe125c196801f01860d340b186ef00420c4426380dd1d05017602e8be68043003403f832d003e002c24b8041097635d4061834d0dde058c05f820f0ca6029cade8277004259dc1f48b6f1a1e207a053c00b00fe0cb400f80c3069a12ecba786530dde058c1078497008203340df8d3920120bcc1f48b6f258a207a00fc00b008202fc24b80cd001a1324260975325ea168c06e8531032e0d440a3819b2c7a116c00f407f865a010403f824105de029c005800d244a13d4049c0c3015a0d3203fc0a70016010406685d7045e17a42f0834d00fe10941a886ef2b5658f4ade9225044a330411683090eba11440498105047e1532053c00b0082029c0db81c3037e0534804814905ee0bbc10585d70bd20d3403f84252c7a035472682250127024c7b6823f1e19029e0058041019a029c2e685d701cf008c17740a78082002c073822f014d039e06682ef05d6008a053c34d0dde002c02080bf019a08c42f485e100fe10941a881312c7a116c3ae80d51982029c8d384a30ab90356029804d063902fe066872c8083002c07d80c3069a1bbc378804101aa0b7407382bf2a0e08bc05f82750bd20d9c212821b0742055205fc00b01f6030c02080bf061200d40f28fbe817f002c05f81092dad02fe00580fb01860d3437886ef01aa0b7407395bd200e02fa073c34d030e07ac11897192a09035600580fb01860d3413586f10dde06ec0e095bd1a220b0c80381da8083002c07d8041067e094c18984c701aa07047ef40d581860d34006818703d608c4a05404181f6002c061834d04d60d4c1aa8b610b460afc0668040817f168c10040b580e20bb412e8a98810f046c0b4827a80c70884174939e809f00ac064403d9cb237dc6b7925d1d9900ae11f8f648043033417a82f3053e0a2200fc43f08ed002e066801f005600f40058f77217e446415f8e4d2ede0faa005c03d003e002c1108eaa8017007c015800b044238fa005c00d01f6007c005802b007a013c20f803501aa105c0d2802104423c1c782847f25ae5b3492684eb0e82018c78684b306de192c788402184420082027d4cd0a3204dc11084991e1d00f6066833700560da40b4831904664c5c016803105820bcc0c8831308be0c7a01bc02d04660c1c05a402b807a02fc01b974d005645148a38271027d00de923803d017e039c0278087006e045a027c00d01f6491c01e80bf015a0d3420f803501ce08d4091800b196e3e6c027814301e502b637786f1259e02b2027ced3001a035433284830cd23eec7b6841705ee3e8c027924c817f039c01e800d01720bfc13b9225037200d401b82cb010e02fa073c0c7003d02b63779786807b007c1fe970a801703ec006801f076210741a686ef0de2002c89f82ab07fa5204007c1691c76079a005c00d01f610741a686f10dde0ec400f800b253e0e843ae832f001e0c14104815505e1003e0b483fd053218eca408360801703ec006841d069a103c20c801f007a02b419b802b0016039c15b82c105860afcb1e8e4d07d6003c373863b0bf638ec844400f8de21bbcade845b028e003c05340e7819a0a3a056c00d01f610741a686f10dde106406680e7015a4d9c07b839f028a4e6c0954145869a03341e8804d028e0d0c1b440ad8762007c0b483fd053202b400680fb019a107426a83c7078a04ae5b7828e81ef039c01e800d01f610741a686f10dde4d9c10480f7048a3934bbf800d01f6106401a83b1003e509caf486e31416051207bc00d01f610741a686ef0de24d9c20c80cd0abe03040539687231a116c396810923f9039e066963d01ee0a3a01ec0fb001a107401e40ada902051201ec0bb019a0bdc1a18d6c803f0a3400f807114662f245e981d722d60cbca918320803f00f4006828d0a6602e41b7801f149e2fb402880d90101007e00f95ad0c86227476b8815015a0e5451340ada79e02b201ec28d007a04ac29c80a31486016c0b780e7154904ae5278bed00bf01440c28080807b00f45278bed00a202040ac93ce807b0a3401e801f8146007c521403d851a03ec0958fa307b60f6400681c9083e107401a8f9b007a017c7d595ad0c86))) (q (ReplayFast.packedGroup 6 0xec401a801129624eb49d340158002004c066830905f63ba416b80148023000403c80050762006401780350516074c066802b002a0bdc1a08ee92d1a0b4c00881b5203a0f42015c00107620b5c1ae802b1dd21bdc2988307231a5d2201ac01302d2046c01a40378002074c06682d91b620052017c001000a004c00c83b100f200bc1848037002215a401d80772dde0a4a01dc02f06b60c1c0098309000a074c123832d084e4634b1e819e806f004c18483b103a64a7c09d8035806a4e7c30796ee806b00dc6e482431b7100be0008079000a006400984f50832033477482d705a6004410f81e903f206d494f82a1086610d421b82c5018200bc0b480e52bae0f2a017c32d041100ae000801303a60d5c16b82d91dd20c241b98569077206ba00cc0050026074c27a841900320e840158f7708be02540e581608057001400c83a122dd008e009830906b60c1c0ca401980a6033411440059592004c011802f0432001406880b5005607ca002c001005e0064011800500f2074c0669171006a097c21296d325d100d6000811b002605a403c803528a900be00080190046001403c802e806f004c03b9447052500d6a1c976f273d00be08d801302d210940178569030600ae149976f2871008e0008005003201e40e98425004600bc77483730002004c18482f7065a074c12380cd084e0054168802b03a60334a5882fd25d100be00082d72e6e07a2015c0010026033418182f706b60c1c00a9235032a0b44ba4820302060c3c19440238002001400c8079084a074c0118372804f21841f5402383a6091c06684271a1a45c487e92e8800b000403c801303a60cac01180050236091c1968da1004e119477440278002046c14580cd05ae00440fc801501f23b0c21a95bc800b000401180190656004c0e9800505ae004410f81f9004e0a2c761819501ba4074263402780020064011800505ae07e4299841300220b4c03c80130b2a4f24013802b00ee0a4c1108c6b2e1500ae0008023065601e40099455005250e49cf86e72819009e00082d703d20a84b64930e80470d6c0f6400580020cac03c80131dd23b2c10c80050046034405a8b0515920fac6d5863b0525008e00080791dd20cac066828b0046087c013819506820054213815c804f004c06e8301098d008e00080cd034e086419782d911920fac430813d2eb60652002ce550026033434f86a303560d2c01188c91afe0fac197835d220621843d7813d0fa6009415a819516c2037426390e50009009688382a48033004c27a40158026074c00a401180020b5c1b881e8801f1b8c035400dae16033a001c0670236003c02c82a900020bdc1818315001a509c0b5949b07d60834192824f04a2286400180db01ad003e000801300ce046c18a8c21001e00440e6800d284e210cbaa816b10ca088424a8a4f04464a6c525400d8026073c2968207047a0fac059800d0f5e43445274011839e51ac1b683eb0fa60274a138842801f046c03381d11b7a0a0400781d129fa0db2007c1d1184208641b687db0fa61bac3c294fb2bb236f400981cf040e0db414487d31bd62054851863b064100360778084801700040508079013605da000c00103a6004c0fa800b01860c341ab835d001a00441f580270572023401b8247023a021c4c6800e80230094006800103ea002c061802b0022393400c92388057003400081f50016030c186835d06be00dc0984025801a00040fa800b01860c341ae835f0026091459f400d869e0034017802b004e009400081f50016030c186835d06ae004c3738217055e075c64781f718ad00be01380250002004cb6e82690c76053a015c027004a00040fa800b01860c341ab832f0026211c8b9907703ae016c1024027804a00040fa800b01860c341ab832f07d6509c4d54025800207d400580c300e205cc012815f02ce493c06f4025801605cc038800103ea030c1868357004a4f9c0d14025801605cc038800103ea030c186835727ce043c0229431007d003600081f50016030c006830d06ba0d5c1af8013083e10740668473043a030401286e5246a080c31490ad0032008c0ad8169023601ba012c00103ea002c006841f083a092a00ac0f103f1004600081f5128e0c62005c001002603ea002c497040500060028001020e002c16f800d03be188400a802b128e009405e8303004e00f401d84b5002200d2015d247244a04c40e28107001a077c9e59773287202dc006939f03be0d645038958804b0004083800b05be17e400681df004a02ec05482f7005600bc12682892ee639349cf943906b20884503863b1e2900be00a8001020e002c00681df05de00bc8eb849b09de4bd42c084c51c9a05741ac402f8016005400081070076044c174802e805703346024025802a003400581df05be18840008107039e00aca83803d004a027401dc00d03be0f24277804f25ea393424a4025801a077c0e7833d004a02741d1402b802a003400581df05be18840008107019a0bc40c8802b04620b8c01e803b067a00940fb84ef1c9a042c1e4403d801a077c16f862104624ca48eb849b09de4bd45b88e4d092a00f201dc113285e0004083800b018200bc2978134805f0004a379439066a0a92015d42d05de0a8c0c34015801a002c0ef82df0c4203342ee85cf0baa0d2400a802703fe45c477b82f7050a) (q (ReplayFast.packedGroup 6 0x834527815f064e233c371800302d20a4c6e48dbd2a9a11ac24c82f70cd602ac5b0800880330034a1380c5000a033400a811102d6526c24a83eb041a0954527815f14861b8c1ee4015801a001400a400d819a008c00c810f02e6016c0eb80250dc6041c00682af2e165014aa687d30c7a1ebc3dd8b7f2552023c03683092eae2b7a012c019021e05cc012805b03ae01840404029857e05d200cc025005205cc0168019002e0a6c9c7883d113a530c29c8070805b00a401680190dc600bc0b9402d8c760602014c025005a00a400c86e300625c2c5e44031808e4f9c10c822b042d00beae781fd219d00b60148025014500a600c802900321b8c14d87d3004d00a60eb95c9280e1ebc1678219076e08ac56d4027aba20a6c12c401981a600640028021004b0334011c255016d008601083651799008614d883d0fa607f40fd876e803300140b9807121462064427816d00a1005e342948e80270c94206400183b20002005c0790001001e0008019001601e4061800700260f2405085dd1e7e005c11c8f74802f000400580c300260f2403c80070142177400b40198016030c20280010016030c009801900f2001c1e480a10bba3e0c00bd02b067a0c0c5a28064802700040058079002e004c29681d9000e01ec2c64013802e05a2003c0010016030c00385f900f2038408080e30792062c00c84c1050e40c40008013018601e400080b70472050479f82d71f810066157808a800f001c00bc0010016076412340078016030c07080072062098c0e682811a7200441fa80c504da0fac83c801593ae03f44ee400b80020054024800b0676091c00a800b0b120c42005c00b02d2005c15f801902fa4a8200cc001002a002c0a58168802f000400a800b02d20124123800b000a073400b817324e6006415d8b7e80330014939873d0145005e0008015001605a40248309065a073400c80210dc61cf410b82690072005c10c818f2bb10086002802107d6292437380a48043043c1668bed00be2f4a00cc00500322e4c5c48a1f030a06c200cc019284e09a408783732566109a00cc6e3291e043c50b80571429002e0008015009206f412a857b0b06002c82480f501d606dc00c82972475006600080150b060124103400b800206f412a80150092002c0108001037a095400a800b02f60d14113804d079206d42c1828104ae4f340fb8272802f04340938152802b06f40ee81cf0de21bbc184933502d20cdc00a8017055a023c0e38465033a06dc5b04017802a06f40ee81cf02d21bc4188842908560f9c5ab916f274e022418e4015837a07740e7830b061205a40e383c9076a09141418001037a07740e7830b061205a40e383c9076a09fc11d4011818602da002c011002a248c0008005002a07c406683310baa078416881e8802b0094564801707d6005400c81d305ee0d6c0118373060204f4213845b1eee00b412494272519009600b8ac907d6009410c9103002a0c0400b8032804b00440028ef0802f005400b801306120c045648011000a074c066802500b6043c0b98ef11906595410c80ed1421009600b8013061200640088005003b37c411c8de0802f005400c8011000a36a492380231de2000416c81f91eee451200ac001002e0b64002801302d200646d4801715920fac15c832f003a086416487ad0f5e43c43e980152b16009404a8032804b005c1978ac907d60ae400e821905921eb487887af0fa60054ac587b51036009c09e80c5004a0444a778452804b031456483eb0572007410c82c90f5a41f400981d3019a10b401282e7244e274429a89d4804b2b241f582b9003a0864164843f00650076000801705a20ca41ae832f0022001477881ed060e02841d8801d005a00bc2168025087e031456483eb0026074c066901105ce00a415289d11fee4b74883402f802e0d7418381ed08ea009600b82a715920fac1978025006602ca012c0c5054a0444bbd89cc803b2b241f5824904c212141d787d30049005e008800503d2007414e801704ce0c1c7784017959207e40f4801d0c5600c48a28005002605a400c862d00220c6c6bf91d1002e114c6d483eb0dce1bdc04a81f10bf200bc0b482791a460a9c4ea903b139900be15b821900660b2200bc1f903d200743158031228a004c0b48019000a36a40f4801d0c5600c4008831b056e004c564800503a6033406283eb05ce27644c68016803b0044017803106360adc0fc9145000a2b2400981690032007431b843f1b5200cc0598121059100ce56483eb0dce509c825401d80660044017803106360adc0fc9145000a14cc00981690032074c06680f105ee007431b842d011a09cc10c82c91b521eb4062907d244d0076019801d005e07a4041863680670044017803106360b040fc801303a60334112803501e202bc05482f7006637640488272806b18dc03a81288063000400880cd05860b5417c402f83d22b2400880cd0d3e1a8417c9243006e0c6c7bb86570c52114c016c6f706c500ae34180428033046c18081d306e652c4002801908ca064caec80cd06464e9c1968f5d03da4ba40504019800a07c475a94b103a60064050833103dd006608d801303a6091c2604015a20e055a008c00105ae033400281f103d217140f181f9042a0844018802d08be10f431b4005800201e40028019005e005400984f50832) (ReplayFast.packedGroup 5 0x800d0006004c003800b00120012005c00103be05cc0bc8bb90c7614bc07481b3094a1f4c0bf825a8013004c11a8007025a0004087800703be046c0048059050237c400e823f261e3752004c0010236000c359800703be0dd46d481230265001e0098003000e08d4004800b17d20464004400b8a720364008400982e605e405181d7071226f4570832f0051001e0098003000b1b8cb858a4a8007004c00180051782001c22a8235099e138440e87b704420b3a003c003000a2f0431d8221001e13745ce400580160022001c00517ed000600180070dca0002003c0192e16005400b800700060044035810725525ce200cd70b000a005c001801100d600640078b988033003c0968001171e11b44604017800a005a005c00b044200acb8540178006004400b86e301fa01ac0078b7e802f02dc5164001800204ea007c001048d000e00b80050006004405b8a19001e293a001c019000602dc4eb4003802200640678015016e04441578007003607540018a428037033c08880090016046c6e24019802a000400c8009001600440039005094a006c31d81148037088400485f90132219a00cc0090bf20044110812f014611b40924017800a025c07e801e8023000400b8247001200440b980190132030c009807d035100660008011044200242fc863b002e05cc00989590b76214c3db8019018600fc158947d0351006600880170c7600242fc82210b76214c3db8015000e0884167810725520a9200bc011001217e40b9801701325bba00bc0090bf205cc00980c305220632008c15f0026032c0088008802700040098173018e00640af810f048e0acc00b40198012002c0638013000a16f40288643023605cc0c481111c560994034801c8027031c002801b00260064010808117da06145e940218d62190c01180a303ae340c01040238c861b8c14d87d3113a4bfc1978335004e054200cc0130036001400c80c7154a033c557883f1535004e0668019018e04b40028aaf0b7a2aa4197833500262972010caa9065e0de413e401b818e00644eb85bd000a293c32186e3000212644348247284d0066157800502ca046c0338111018e16f40018169052636f41328dcb0c86008452740018002002200ac621001100360618009801a002400d801508ca0b1a006c00d284e001400c813902be1b8cb594019801a0334a138009000a006c00c8a4f2bd2047a00dc12d0011006637182af203e21bc44581a12e160cbc39d907d07d62864513801b016209545214015811e0cb429892a905d206741998337048a3ddc2a083171a71002600680c5002a044400c811b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38136 : (runProg 6 (evenMask 217) (s38136,get4 s38136 0) p38136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h86 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u117 (R u86 Z2807 86) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4833 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1828 4),(R Z5915 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2671 56),(R Z7134 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z286,Z3862,Z286,Z286⟩,⟨(R u7 Z1137 7),Z5000,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z6434 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7300,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R Z5589 u107 107),Z1459,Z1459⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,⟨(R Z3233 u64 64),Z7520,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z684,(R Z4595 u107 107),Z684,Z684⟩,⟨Z1644,(R Z5715 u106 106),Z1644,Z1644⟩,⟨Z2491,Z7010,Z2491,Z2491⟩,⟨Z3449,Z7717,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1865,Z6127,Z1865,Z1865⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7164,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5031,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6526,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7390,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4427,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R Z5623 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z6916,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3294 126),(R Z7568 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z705,Z4647,Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2530 u53 53),Z7042,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3512,(R (R Z7750 u28 28) u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z983 20),(R Z4882 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u117 Z1911 117),Z6202,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2825,Z7210,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4012 u76 76) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5519,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2077 u120 120),(R Z6587 u44 44),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7421,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z620,Z4467,Z620,Z620⟩,⟨(R u91 Z1580 91),Z5655,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,Z6939,Z2415,Z2415⟩,⟨Z3351,Z7609,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4730,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5782 u106 106),Z1734,Z1734⟩,⟨Z2620,Z7075,Z2620,Z2620⟩,⟨Z3595,(R Z7772 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3824,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u86 Z1104 86),Z4977,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1952,(R Z6362 u28 28),Z1952,Z1952⟩,⟨(R u56 Z2881 56),(R Z7255 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4082 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1377 91),(R Z5546 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6686,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3123,Z7481,Z3123,Z3123⟩⟩,⟨⟨Z650,(R (R Z4554 u106 106) u107 107),Z650,Z650⟩,⟨Z1603,(R Z5679 u107 107),Z1603,Z1603⟩,⟨(R Z2453 u107 107),Z6979,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3390,(R Z7683 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z783,(R Z4814 u76 76),Z783,Z783⟩,⟨(R Z1790 u3 3),(R Z5826 u114 114),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2652,(R Z7103 u44 44),Z2652,Z2652⟩,⟨Z3633,(R Z7823 u44 44),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4839 u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6054,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u20 Z2676 20),Z7145,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u86 Z290 86),Z3868,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1145 7),Z5011,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6446,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7338,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4384 u106 106),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1471 u30 30),(R Z5602 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),Z6896,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,(R Z7526 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z690,(R Z4614 u107 107),Z690,Z690⟩,⟨Z1651,(R Z5724 u107 107),Z1651,Z1651⟩,⟨Z2498,Z7019,Z2498,Z2498⟩,⟨Z3455,(R Z7728 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z921 20),(R (R Z4863 u76 76) u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1869 u68 68),Z6138,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u117 Z2757 117),(R Z7168 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),Z5041,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2042 56),(R Z6542 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z7400,Z3018,Z3018⟩⟩,⟨⟨(R Z515 u3 3),(R Z4435 u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5630,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u126 Z2382 126),(R Z6922 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3315 u120 120),Z7586,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z714 7),Z4655,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z5762 u106 106) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7049 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3522,(R Z7754 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z4888 u76 76),Z1023,Z1023⟩,⟨Z1925,Z6247,Z1925,Z1925⟩,⟨(R u56 Z2834 56),(R Z7217 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4022 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5524,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z6614 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7440 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z626,(R Z4491 u114 114),Z626,Z626⟩,⟨(R u91 Z1584 91),Z5662,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z6960,Z2429,Z2429⟩,⟨Z3359,Z7616,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R Z4738 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5796 u107 107) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2634,Z7080,Z2634,Z2634⟩,⟨Z3609,Z7798,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1113 86),(R Z4982 u107 107),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,⟨(R u56 Z2888 56),Z7270,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4087 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R Z5557 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2204,(R Z6698 u44 44),Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z7490,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z654,(R Z4564 u106 106),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5685,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6984,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3422,(R Z7692 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z798,(R Z4818 u76 76),Z798,Z798⟩,⟨Z1797,(R Z5838 u114 114),Z1797,Z1797⟩,⟨Z2658,(R Z7118 u28 28),Z2658,Z2658⟩,⟨Z3644,(R Z7829 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4848 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,Z6098,Z1847,Z1847⟩,⟨(R u20 Z2681 20),Z7150,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5016 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z6498,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7357 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4394,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1479,(R Z5609 u106 106),Z1479,Z1479⟩,⟨Z2325,Z6900,Z2325,Z2325⟩,⟨Z3257,(R Z7530 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z695,Z4623,Z695,Z695⟩,⟨Z1656,Z5736,Z1656,Z1656⟩,⟨Z2503,Z7024,Z2503,Z2503⟩,⟨Z3470,(R Z7738 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R (R Z4869 u76 76) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1894 u53 53),(R Z6155 u44 44),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7191,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3994 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u86 Z1210 86),Z5049,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2052,(R Z6551 u28 28),Z2052,Z2052⟩,⟨(R u57 Z3029 57),(R Z7407 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4443,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1555,Z5637,Z1555,Z1555⟩,⟨(R u126 Z2394 126),Z6927,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3321,(R Z7591 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4671,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5768 u106 106) u114 114),Z1712,Z1712⟩,⟨Z2579,Z7055,Z2579,Z2579⟩,⟨Z3566,(R Z7761 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),(R Z4897 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1936,Z6294,Z1936,Z1936⟩,⟨(R u117 Z2863 117),(R Z7238 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4030 u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1368 91),(R Z5532 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2089 57),Z6634,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,(R Z7448 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z632,(R Z4519 u107 107),Z632,Z632⟩,⟨Z1589,(R (R Z5666 u106 106) u114 114),Z1589,Z1589⟩,⟨Z2437,Z6969,Z2437,Z2437⟩,⟨Z3376,(R Z7628 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z770,(R (R Z4742 u76 76) u107 107),Z770,Z770⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5805 u107 107) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2643,(R Z7085 u28 28),Z2643,Z2643⟩,⟨Z3614,Z7806,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u86 Z1124 86) u118 118),Z4989,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R Z1971 u118 118),Z6406,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u56 Z2897 56),Z7285,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4099 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z5565,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2285,Z6884,Z2285,Z2285⟩,⟨(R u126 Z3203 126),(R Z7497 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4571 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1634,Z5691,Z1634,Z1634⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6995 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z7696 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z805 u76 76),(R Z4824 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1816 u107 107),Z5846,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2662,(R Z7124 u44 44),Z2662,Z2662⟩,⟨Z3651,Z7846,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4853 u76 76) u114 114),Z864,Z864⟩,⟨Z1855,Z6111,Z1855,Z1855⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7156,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z5022 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7372,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4415,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5615 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,⟨(R Z3261 u125 125),Z7550,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z701,Z4631,Z701,Z701⟩,⟨(R u1 Z1666 1),(R Z5742 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7036,Z2507,Z2507⟩,⟨Z3500,(R (R Z7744 u28 28) u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3757,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z4875 u76 76) u107 107),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u117 Z1900 117),Z6178,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7198 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4006 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5511 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2067,(R Z6562 u28 28),Z2067,Z2067⟩,⟨(R u121 Z3046 121),Z7416,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4451,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z5645,Z1568,Z1568⟩,⟨Z2407,Z6932,Z2407,Z2407⟩,⟨Z3333,(R Z7595 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),(R Z4690 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R (R Z5774 u106 106) u114 114),Z1723,Z1723⟩,⟨(R Z2585 u58 58),Z7068,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,(R (R Z7765 u28 28) u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4969 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1948 u46 46),(R Z6334 u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2868,(R Z7249 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1373 91),Z5541,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2128 121),Z6650,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3118,Z7454,Z3118,Z3118⟩⟩,⟨⟨Z644,(R Z4532 u114 114),Z644,Z644⟩,⟨Z1594,(R Z5672 u107 107),Z1594,Z1594⟩,⟨(R Z2449 u107 107),Z6975,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3384,(R Z7663 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z778,(R Z4746 u76 76),Z778,Z778⟩,⟨Z1779,(R Z5817 u114 114),Z1779,Z1779⟩,⟨Z2647,Z7096,Z2647,Z2647⟩,⟨Z3618,(R Z7812 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3858,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z4993 u107 107),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z1976 u118 118),Z6418,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7290,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4118,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1393 91),Z5579,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6888,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7514,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z679,(R Z4587 u106 106),Z679,Z679⟩,⟨Z1640,(R Z5697 u114 114),Z1640,Z1640⟩,⟨Z2486,Z7002,Z2486,Z2486⟩,⟨Z3443,Z7710,Z3443,Z3443⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4829 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1821,(R Z5862 u114 114),Z1821,Z1821⟩,⟨Z2666,(R Z7130 u28 28),Z2666,Z2666⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z4836 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1830,Z5931,Z1830,Z1830⟩,⟨(R u56 Z2672 56),(R Z7135 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u86 Z287 86),Z3863,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1139 7),(R Z5002 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z6435 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z7302,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5592 u114 114),Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z6893,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7522 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z686,(R (R Z4599 u107 107) u114 114),Z686,Z686⟩,⟨Z1646,(R Z5716 u106 106),Z1646,Z1646⟩,⟨Z2493,Z7013,Z2493,Z2493⟩,⟨Z3451,(R Z7723 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z884 26),(R (R Z4860 u76 76) u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1866 u68 68),(R Z6130 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7165,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3885,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1175 71),Z5034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6530,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7391,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4430 u106 106),Z493,Z493⟩,⟨(R u126 Z1530 126),Z5625,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2346 u125 125),Z6918,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7578 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4650 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7043 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z4883 u76 76) u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2830 56),(R Z7211 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z334,(R (R Z4014 u76 76) u107 107),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5521,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,Z6594,Z2078,Z2078⟩,⟨Z3071,Z7427,Z3071,Z3071⟩⟩,⟨⟨Z621,(R Z4474 u106 106),Z621,Z621⟩,⟨Z1581,(R Z5657 u114 114),Z1581,Z1581⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,⟨Z3352,Z7610,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4731,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5788 u106 106),Z1735,Z1735⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,⟨Z3596,Z7773,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3826,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u86 Z1105 86),Z4978,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1954,Z6366,Z1954,Z1954⟩,⟨(R u56 Z2882 56),Z7265,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4083 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1378 91),(R Z5549 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6690 u44 44),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7483 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z651,(R (R Z4555 u106 106) u107 107),Z651,Z651⟩,⟨Z1606,Z5680,Z1606,Z1606⟩,⟨Z2454,Z6980,Z2454,Z2454⟩,⟨Z3412,(R Z7688 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z787,(R Z4815 u76 76),Z787,Z787⟩,⟨(R Z1791 u3 3),(R Z5827 u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2655,Z7104,Z2655,Z2655⟩,⟨Z3635,Z7825,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4841 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u44 44),Z6058,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2677 56),Z7147,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨(R u7 Z1146 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7348,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4386 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1472 u30 30),Z5603,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,(R Z6897 u44 44),Z2321,Z2321⟩,⟨Z3254,(R (R Z7527 u28 28) u44 44),Z3254,Z3254⟩⟩,⟨⟨Z691,(R Z4615 u107 107),Z691,Z691⟩,⟨Z1652,(R Z5726 u114 114),Z1652,Z1652⟩,⟨Z2499,Z7020,Z2499,Z2499⟩,⟨Z3456,(R Z7729 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z4866 u76 76) u106 106),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z1870 u68 68),Z6142,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2758 117),(R Z7169 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3974 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5042 u114 114),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2044 56),(R Z6543 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4439,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u126 Z1542 126),(R Z5632 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6923,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5763 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7050,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3524,(R Z7756 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1044 u22 22),(R (R Z4889 u76 76) u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1928,Z6271,Z1928,Z1928⟩,⟨Z2843,(R Z7223 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z338 7),(R Z4023 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5526 u114 114),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),(R Z6615 u44 44),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7442,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z628,Z4506,Z628,Z628⟩,⟨(R u91 Z1585 91),(R (R Z5663 u106 106) u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,(R Z6961 u28 28),Z2430,Z2430⟩,⟨Z3372,(R Z7623 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z754,(R Z4739 u76 76),Z754,Z754⟩,⟨(R Z1760 u106 106),(R Z5800 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z7081,Z2635,Z2635⟩,⟨Z3610,(R Z7799 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1114 86),Z4983,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1963,Z6395,Z1963,Z1963⟩,⟨(R u56 Z2890 56),Z7273,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4091,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R Z5560 u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6699 u44 44),Z2207,Z2207⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7491 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4566 u106 106) u114 114),Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),Z5686,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6986,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R (R Z7693 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨Z799,(R Z4819 u76 76),Z799,Z799⟩,⟨(R Z1813 u107 107),(R Z5841 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2659,Z7119,Z2659,Z2659⟩,⟨Z3645,Z7835,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3707,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z851 65),(R (R Z4849 u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,Z6102,Z1849,Z1849⟩,⟨(R u20 Z2682 20),Z7153,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z302 7),Z3877,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5019 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z6502,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7359 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4399 u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1485,(R Z5610 u106 106),Z1485,Z1485⟩,⟨Z2326,Z6905,Z2326,Z2326⟩,⟨(R Z3258 u125 125),Z7541,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z696,Z4624,Z696,Z696⟩,⟨Z1658,Z5737,Z1658,Z1658⟩,⟨Z2504,Z7025,Z2504,Z2504⟩,⟨Z3471,(R Z7741 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u53 53),Z6162,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7192 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3995 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 Z1222 86),Z5050,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2057,(R (R Z6554 u28 28) u44 44),Z2057,Z2057⟩,⟨(R u57 Z3030 57),Z7409,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z547,(R Z4446 u114 114),Z547,Z547⟩,⟨Z1556,(R Z5638 u114 114),Z1556,Z1556⟩,⟨Z2401,(R Z6928 u44 44),Z2401,Z2401⟩,⟨Z3326,(R Z7592 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4675 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R Z5769 u106 106),Z1713,Z1713⟩,⟨(R Z2581 u58 58),(R Z7058 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3568,(R Z7762 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4903 u76 76),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨(R u117 Z2864 117),Z7243,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4042 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1369 91),Z5534,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2095 57),(R Z6638 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,(R Z7450 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z635,Z4523,Z635,Z635⟩,⟨(R u91 Z1590 91),(R Z5667 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2441,Z6970,Z2441,Z2441⟩,⟨Z3378,(R Z7629 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4743 u76 76),Z771,Z771⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5806 u107 107) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2644,Z7090,Z2644,Z2644⟩,⟨Z3615,(R Z7808 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u86 Z1125 86) u118 118),Z4990,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z1973 u118 118),(R Z6410 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7287 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4103,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),(R Z5566 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6885,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3205 126),Z7498,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4582 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1635,Z5692,Z1635,Z1635⟩,⟨Z2481,(R Z6996 u28 28),Z2481,Z2481⟩,⟨Z3430,Z7705,Z3430,Z3430⟩⟩,⟨⟨(R Z806 u76 76),(R Z4825 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1817 u107 107),Z5852,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2663,Z7126,Z2663,Z2663⟩,⟨Z3656,Z7847,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z4854 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1856,Z6114,Z1856,Z1856⟩,⟨Z2700,Z7158,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5023 u107 107) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6518 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7375,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4418,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1496 u125 125),(R Z5616 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,Z6911,Z2339,Z2339⟩,⟨(R Z3263 u125 125),(R Z7557 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z702,Z4643,Z702,Z702⟩,⟨(R u1 Z1672 1),Z5745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7038,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7745 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z977 20),(R Z4876 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1902,Z6182,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7199,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4007 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),Z5513,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2069,(R Z6563 u28 28),Z2069,Z2069⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7418,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4462,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1574 u27 27),Z5652,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2408,Z6933,Z2408,Z2408⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R Z5777 u106 106) u114 114),Z1724,Z1724⟩,⟨(R Z2586 u58 58),Z7069,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3591,(R Z7766 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),Z4971,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),Z6342,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2869,(R Z7252 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1374 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6666,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3119,Z7461,Z3119,Z3119⟩⟩,⟨⟨Z646,Z4535,Z646,Z646⟩,⟨Z1595,(R Z5673 u107 107),Z1595,Z1595⟩,⟨(R Z2450 u107 107),Z6976,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3385,Z7665,Z3385,Z3385⟩⟩,⟨⟨Z779,(R Z4749 u76 76),Z779,Z779⟩,⟨Z1782,Z5818,Z1782,Z1782⟩,⟨Z2648,(R Z7097 u28 28),Z2648,Z2648⟩,⟨Z3619,(R Z7813 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z269,Z3859,Z269,Z269⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z7293,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),Z5586,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6889,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3211,Z7515,Z3211,Z3211⟩⟩,⟨⟨Z680,(R Z4590 u107 107),Z680,Z680⟩,⟨Z1641,Z5700,Z1641,Z1641⟩,⟨Z2487,Z7003,Z2487,Z2487⟩,⟨Z3445,Z7713,Z3445,Z3445⟩⟩,⟨⟨(R Z810 u76 76),(R Z4830 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u4 Z1822 4),Z5868,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2667 56),(R Z7131 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z4837 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1831 4),Z6030,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7136 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨(R u7 Z1141 7),Z5004,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6438,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7322 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,(R Z4382 u106 106),Z436,Z436⟩,⟨(R Z1469 u30 30),Z5596,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),Z6894,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7523 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z687,(R Z4602 u107 107),Z687,Z687⟩,⟨Z1649,(R (R Z5719 u107 107) u114 114),Z1649,Z1649⟩,⟨Z2495,Z7016,Z2495,Z2495⟩,⟨Z3452,Z7725,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4861 u76 76) u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1867 u68 68),(R Z6131 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7166,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,(R Z5036 u114 114),Z1177,Z1177⟩,⟨Z2030,(R Z6538 u28 28),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7393 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z500,(R Z4431 u106 106),Z500,Z500⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5626 u114 114),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R Z2347 u125 125),Z6919,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3303 126),Z7581,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4651 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7045,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z7752 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z4884 u76 76),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1919,(R Z6218 u44 44),Z1919,Z1919⟩,⟨(R u56 Z2831 56),Z7213,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4018 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1279 121),(R Z5522 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),Z6602,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7437,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z623,(R Z4478 u107 107),Z623,Z623⟩,⟨Z1582,Z5658,Z1582,Z1582⟩,⟨Z2423,Z6953,Z2423,Z2423⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4732,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R (R Z5790 u107 107) u114 114),Z1739,Z1739⟩,⟨Z2625,(R Z7078 u44 44),Z2625,Z2625⟩,⟨Z3606,Z7774,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u86 Z1107 86),Z4979,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R u56 Z2884 56),Z7267,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4084 u106 106),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1379 91),(R Z5550 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6694 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7484 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z652,(R Z4559 u106 106),Z652,Z652⟩,⟨Z1614,(R Z5681 u114 114),Z1614,Z1614⟩,⟨Z2463,Z6981,Z2463,Z2463⟩,⟨Z3413,(R Z7689 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z788,(R (R Z4816 u76 76) u106 106),Z788,Z788⟩,⟨Z1792,Z5830,Z1792,Z1792⟩,⟨Z2656,Z7105,Z2656,Z2656⟩,⟨Z3639,(R Z7827 u44 44),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4843 u76 76) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z6062 u28 28),Z1845,Z1845⟩,⟨(R u56 Z2678 56),(R Z7148 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u86 Z292 86),Z3874,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u7 Z1148 7),(R Z5013 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z6494 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7354 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R Z4387 u107 107),Z453,Z453⟩,⟨Z1475,Z5607,Z1475,Z1475⟩,⟨Z2322,Z6898,Z2322,Z2322⟩,⟨Z3255,(R Z7528 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z692,(R Z4618 u107 107),Z692,Z692⟩,⟨Z1654,Z5730,Z1654,Z1654⟩,⟨Z2501,Z7021,Z2501,Z2501⟩,⟨Z3458,Z7732,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R (R Z4867 u76 76) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,Z6151,Z1871,Z1871⟩,⟨(R u117 Z2761 117),Z7175,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3975 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1191 56),(R Z5045 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2046 56),(R Z6547 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3020 57),Z7404,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4440,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5633,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u126 Z2388 126),Z6925,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5766 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z7051,Z2570,Z2570⟩,⟨Z3563,(R (R Z7759 u28 28) u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z4892 u76 76) u114 114),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1930,(R Z6278 u44 44),Z1930,Z1930⟩,⟨(R Z2851 u53 53),Z7224,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4026 u76 76) u114 114),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5527,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,⟨Z3105,(R Z7445 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z629,Z4508,Z629,Z629⟩,⟨(R u91 Z1586 91),(R Z5664 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,Z6964,Z2431,Z2431⟩,⟨Z3373,Z7625,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4740 u76 76),Z758,Z758⟩,⟨(R Z1761 u114 114),(R Z5801 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2640,Z7082,Z2640,Z2640⟩,⟨Z3611,Z7801,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3832,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1116 86),(R Z4985 u114 114),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1965,Z6398,Z1965,Z1965⟩,⟨(R u56 Z2891 56),(R Z7274 u44 44),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u1 Z395 1),Z4094,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1386 91),Z5561,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2210 u44 44),Z6702,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3200 126),Z7494,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z663,(R (R Z4567 u106 106) u114 114),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5687 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6990,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3425,(R Z7694 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z800,(R (R Z4820 u76 76) u114 114),Z800,Z800⟩,⟨Z1814,(R Z5842 u114 114),Z1814,Z1814⟩,⟨Z2660,Z7121,Z2660,Z2660⟩,⟨Z3647,(R Z7843 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4850 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1850,Z6106,Z1850,Z1850⟩,⟨(R u56 Z2683 56),(R Z7154 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z304 7),Z3878,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5020 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z6506,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7360 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,Z4403,Z462,Z462⟩,⟨Z1487,(R (R Z5611 u106 106) u114 114),Z1487,Z1487⟩,⟨Z2332,(R Z6907 u28 28),Z2332,Z2332⟩,⟨(R Z3259 u125 125),Z7547,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z699,(R Z4627 u114 114),Z699,Z699⟩,⟨Z1659,(R Z5738 u114 114),Z1659,Z1659⟩,⟨Z2505,Z7026,Z2505,Z2505⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨(R u20 Z971 20),(R (R Z4871 u76 76) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1897 u53 53),Z6163,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7195,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3998 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5056,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,(R (R Z6555 u28 28) u44 44),Z2058,Z2058⟩,⟨(R u57 Z3032 57),Z7412,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4447 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1557,(R Z5641 u114 114),Z1557,Z1557⟩,⟨Z2402,Z6929,Z2402,Z2402⟩,⟨Z3327,(R (R Z7593 u28 28) u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),(R Z4687 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R Z5772 u106 106),Z1717,Z1717⟩,⟨(R Z2582 u58 58),Z7061,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3569,(R (R Z7763 u28 28) u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3784,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u86 Z1054 86),Z4967,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1940,(R Z6310 u28 28),Z1940,Z1940⟩,⟨(R u117 Z2865 117),Z7246,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4043 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1370 91),(R Z5536 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2099 57),(R Z6639 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3116,(R Z7451 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z637,Z4527,Z637,Z637⟩,⟨(R u91 Z1591 91),(R Z5670 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2443,(R Z6972 u28 28),Z2443,Z2443⟩,⟨Z3380,Z7630,Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z4744 u76 76),Z774,Z774⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨Z2645,(R Z7091 u44 44),Z2645,Z2645⟩,⟨Z3616,Z7809,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u86 Z1126 86) u118 118),Z4991,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6411 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7288 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),(R Z5575 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6886,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z7499,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4583 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R Z5693 u114 114),Z1637,Z1637⟩,⟨Z2482,(R Z6998 u28 28),Z2482,Z2482⟩,⟨Z3439,(R Z7708 u44 44),Z3439,Z3439⟩⟩,⟨⟨(R Z807 u76 76),(R Z4827 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,(R Z5855 u114 114),Z1818,Z1818⟩,⟨Z2664,Z7127,Z2664,Z2664⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),(R Z4857 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1858,Z6118,Z1858,Z1858⟩,⟨(R (R Z2713 u114 114) u120 120),Z7161,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z3882,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5027 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z6519 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7378,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4419,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R Z5617 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2342 u125 125),Z6914,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3291 126),Z7559,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z703,Z4644,Z703,Z703⟩,⟨(R u65 Z1689 65),Z5746,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z7039,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4877 u76 76) u114 114),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u117 Z1903 117),Z6190,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7200,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4010 u76 76) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R Z5515 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,(R Z6566 u28 28),Z2071,Z2071⟩,⟨(R u121 Z3055 121),(R Z7419 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z599,Z4463,Z599,Z599⟩,⟨(R Z1578 u27 27),(R Z5653 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2412,Z6934,Z2412,Z2412⟩,⟨Z3337,Z7605,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4703,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R (R Z5778 u106 106) u114 114),Z1726,Z1726⟩,⟨Z2613,Z7071,Z2613,Z2613⟩,⟨Z3593,(R Z7767 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3821,(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R u117 Z1067 117),(R Z4973 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6350,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2876 u120 120),(R (R Z7253 u28 28) u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4071,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1375 91),(R Z5543 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2145,(R Z6675 u44 44),Z2145,Z2145⟩,⟨Z3120,Z7466,Z3120,Z3120⟩⟩,⟨⟨Z647,Z4547,Z647,Z647⟩,⟨(R u91 Z1597 91),(R (R Z5674 u107 107) u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,Z6977,Z2451,Z2451⟩,⟨Z3386,(R Z7669 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4750 u76 76),Z780,Z780⟩,⟨(R Z1787 u3 3),Z5821,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2649,Z7100,Z2649,Z2649⟩,⟨Z3620,(R Z7814 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3860,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1132 7),(R Z4996 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6426,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7294,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4370,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5587,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6890,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3231,Z7517,Z3231,Z3231⟩⟩,⟨⟨Z682,(R Z4591 u107 107),Z682,Z682⟩,⟨Z1642,(R (R Z5708 u106 106) u107 107),Z1642,Z1642⟩,⟨Z2488,Z7006,Z2488,Z2488⟩,⟨Z3446,(R Z7714 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4831 u76 76),Z811,Z811⟩,⟨Z1824,Z5907,Z1824,Z1824⟩,⟨Z2668,(R Z7132 u28 28),Z2668,Z2668⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),(R Z4838 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1834 4),Z6050,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u20 Z2675 20),Z7143,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u86 Z289 86),Z3866,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u7 Z1143 7),(R Z5006 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6442,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z7337,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R Z4383 u106 106),Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5598 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),Z6895,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3245,(R Z7524 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z689,(R Z4603 u107 107),Z689,Z689⟩,⟨Z1650,(R Z5723 u107 107),Z1650,Z1650⟩,⟨Z2497,Z7017,Z2497,Z2497⟩,⟨Z3454,(R Z7727 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z4862 u76 76) u106 106) u114 114),Z917,Z917⟩,⟨(R Z1868 u68 68),Z6134,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7167 u44 44),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3895 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨(R u56 Z2038 56),(R Z6539 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7398,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4434 u107 107),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u126 Z1536 126),Z5627,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3306 126),(R Z7584 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z5760 u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R Z7753 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4887 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u56 Z2832 56),Z7216,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4019 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5523 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),Z6610,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7439,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4486,Z625,Z625⟩,⟨Z1583,Z5661,Z1583,Z1583⟩,⟨Z2425,Z6959,Z2425,Z2425⟩,⟨Z3355,(R Z7614 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R Z4737 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R Z5794 u107 107),Z1751,Z1751⟩,⟨Z2632,Z7079,Z2632,Z2632⟩,⟨Z3608,(R Z7792 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1108 86),(R Z4981 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1959,(R Z6386 u44 44),Z1959,Z1959⟩,⟨(R u56 Z2885 56),(R Z7268 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z387,(R Z4086 u107 107),Z387,Z387⟩,⟨(R u91 Z1381 91),(R (R Z5553 u107 107) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2202,(R Z6695 u44 44),Z2202,Z2202⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7486,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z653,(R Z4562 u106 106),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5682,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6982 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R Z7690 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z794,(R (R Z4817 u76 76) u107 107),Z794,Z794⟩,⟨Z1794,Z5837,Z1794,Z1794⟩,⟨Z2657,(R Z7108 u28 28),Z2657,Z2657⟩,⟨Z3642,(R Z7828 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4847 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z6086 u44 44),Z1846,Z1846⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7149,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u86 Z293 86),Z3875,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u7 Z1149 7),(R (R Z5015 u106 106) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z6495 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7355 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z456 26),Z4391,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1476,(R (R Z5608 u106 106) u107 107),Z1476,Z1476⟩,⟨Z2323,Z6899,Z2323,Z2323⟩,⟨Z3256,(R Z7529 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z693,(R Z4619 u107 107),Z693,Z693⟩,⟨Z1655,(R Z5732 u114 114),Z1655,Z1655⟩,⟨Z2502,(R Z7023 u44 44),Z2502,Z2502⟩,⟨Z3469,(R Z7736 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R (R Z4868 u76 76) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1893,(R Z6154 u44 44),Z1893,Z1893⟩,⟨(R u117 Z2764 117),Z7189,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3976 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5046 u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2047 56),(R Z6550 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3021 57),Z7406,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4442,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6926,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3320,(R Z7590 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z720 7),Z4670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5767 u106 106),Z1706,Z1706⟩,⟨Z2576,Z7054,Z2576,Z2576⟩,⟨Z3564,(R Z7760 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R (R Z4893 u76 76) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,Z6286,Z1931,Z1931⟩,⟨(R u117 Z2862 117),Z7225,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4028 u76 76) u114 114),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5530,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,(R Z7446 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z631,(R Z4515 u106 106),Z631,Z631⟩,⟨Z1588,(R Z5665 u106 106),Z1588,Z1588⟩,⟨Z2435,Z6965,Z2435,Z2435⟩,⟨Z3375,(R Z7627 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z768,(R (R Z4741 u76 76) u106 106),Z768,Z768⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5802 u107 107) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2642,Z7084,Z2642,Z2642⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1119 86),Z4986,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1968,Z6402,Z1968,Z1968⟩,⟨(R u56 Z2894 56),Z7276,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z396 1),Z4095,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1388 91),Z5564,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2212 u44 44),Z6710,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3202 126),Z7496,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4568 u106 106) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1633,Z5688,Z1633,Z1633⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6993 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3427,(R Z7695 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z804,(R Z4821 u76 76),Z804,Z804⟩,⟨(R Z1815 u107 107),Z5845,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2661,Z7123,Z2661,Z2661⟩,⟨Z3649,(R Z7844 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z4852 u76 76),Z859,Z859⟩,⟨Z1852,Z6110,Z1852,Z1852⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7155,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z305 7),Z3879,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5021 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6510,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7365,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4414,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,(R Z5612 u106 106),Z1490,Z1490⟩,⟨Z2334,Z6908,Z2334,Z2334⟩,⟨(R Z3260 u125 125),(R Z7548 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z700,(R Z4628 u114 114),Z700,Z700⟩,⟨(R u1 Z1663 1),(R Z5741 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,(R Z7032 u44 44),Z2506,Z2506⟩,⟨Z3475,(R Z7743 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R Z4874 u76 76) u107 107),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1899,Z6174,Z1899,Z1899⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7197,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5510,Z1235,Z1235⟩,⟨Z2061,(R Z6559 u28 28),Z2061,Z2061⟩,⟨(R u121 Z3045 121),(R Z7413 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4450,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1562,(R Z5642 u114 114),Z1562,Z1562⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,⟨Z3328,(R Z7594 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R Z4688 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z5773 u106 106),Z1720,Z1720⟩,⟨(R Z2584 u58 58),Z7063,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3570,(R (R Z7764 u28 28) u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4968,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1945 u46 46),(R Z6311 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2866 117),Z7247,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4046 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1372 91),Z5540,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2126 121),Z6646,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R Z7452 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z638,(R Z4531 u114 114),Z638,Z638⟩,⟨(R u91 Z1592 91),(R Z5671 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2448 u107 107),Z6973,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3382,(R Z7647 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z777,(R (R Z4745 u76 76) u114 114),Z777,Z777⟩,⟨Z1773,(R Z5816 u107 107),Z1773,Z1773⟩,⟨Z2646,Z7093,Z2646,Z2646⟩,⟨Z3617,Z7810,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4992 u106 106),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z1975 u118 118),Z6414,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7289 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4115,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1392 91),(R Z5576 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6887,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7512 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4586 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1638,(R Z5696 u114 114),Z1638,Z1638⟩,⟨Z2485,(R Z7000 u28 28),Z2485,Z2485⟩,⟨Z3441,Z7709,Z3441,Z3441⟩⟩,⟨⟨Z808,(R (R Z4828 u76 76) u106 106),Z808,Z808⟩,⟨Z1819,(R Z5856 u114 114),Z1819,Z1819⟩,⟨Z2665,(R Z7129 u28 28),Z2665,Z2665⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z4858 u76 76),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1861,Z6122,Z1861,Z1861⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7163 u44 44),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5030 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6522,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7383,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4422,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5619 u107 107) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2344 u125 125),Z6915,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3293 126),Z7564,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z704,Z4646,Z704,Z704⟩,⟨(R u65 Z1692 65),Z5752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z7040,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z4881 u76 76),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u117 Z1905 117),(R Z6194 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2789 62),(R Z7205 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4011 u76 76) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5516,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2074,Z6582,Z2074,Z2074⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7420,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z609,Z4466,Z609,Z609⟩,⟨(R Z1579 u27 27),(R Z5654 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2413,(R Z6936 u28 28),Z2413,Z2413⟩,⟨Z3341,(R Z7608 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4707,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5781 u106 106),Z1729,Z1729⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩,⟨Z3594,(R Z7768 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3823,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u86 Z1103 86),Z4974,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1951,Z6358,Z1951,Z1951⟩,⟨(R u56 Z2879 56),(R Z7254 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1376 91),(R (R Z5545 u106 106) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6682,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3121,Z7469,Z3121,Z3121⟩⟩,⟨⟨Z649,Z4551,Z649,Z649⟩,⟨(R u91 Z1598 91),(R Z5678 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2452 u107 107),(R Z6978 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3388,(R Z7682 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z782,(R Z4813 u76 76),Z782,Z782⟩,⟨(R Z1788 u3 3),(R Z5823 u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2651,Z7102,Z2651,Z2651⟩,⟨Z3632,Z7815,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3861,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z1135 7),Z4997,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6430,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7297 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5588 u106 106),Z1447,Z1447⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z7518 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z683,(R Z4594 u107 107),Z683,Z683⟩,⟨Z1643,(R (R Z5711 u106 106) u114 114),Z1643,Z1643⟩,⟨Z2489,Z7009,Z2489,Z2489⟩,⟨Z3447,Z7716,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4832 u76 76) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1825 4),Z5911,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u20 Z2670 20),(R (R Z7133 u28 28) u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38136 ok38136)
