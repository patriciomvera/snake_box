import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24518 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (node (lf 864788446912544912) (lf 136347495645270) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709958095064) (lf 882806691161735176) (lf 123709958095064) (lf 123709958095064)) (lf 3424615)) (node (node (lf 1695889) (lf 116561118134336) (lf 1695889) (lf 1695889)) (node (lf 8523341879) (lf 1103492968507588616) (lf 8523341879) (lf 8523341879)) (node (lf 1941733) (lf 6125012668180596998164) (lf 1941733) (lf 1941733)) (lf 109960491499560)) (node (node (lf 18143888236565) (lf 8486367065097252634678) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035937878814244998) (lf 1130525562596212762) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114783927) (lf 792723697592205344) (lf 17114783927) (lf 17114783927)) (lf 1008916277022687304)) (node (node (lf 8486322024707295297670) (lf 105560230510656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 1130514569895690302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522845) (lf 8191246172719034187814) (lf 3522845) (lf 3522845)) (lf 85769021243420))) (node (node (node (lf 1335443) (lf 900814489514475564) (lf 1335443) (lf 1335443)) (node (lf 11437512780695877238806) (lf 1144037459110920282) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134604257418382426148) (lf 6124985642184786214924) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375481)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 1103489670241091596) (lf 175926223028256) (lf 175926223028256)) (node (lf 974965) (lf 828753600833699860) (lf 974965) (lf 974965)) (lf 1035922481624170540)) (node (node (lf 990895282651824268) (lf 9371972910223507357750) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13490512069) (lf 138004682096672) (lf 13490512069) (lf 13490512069)) (node (lf 2089211) (lf 891820483057057824) (lf 2089211) (lf 2089211)) (lf 9329000534)) (node (node (lf 837765199746654346) (lf 954873079279550536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53332287348809) (lf 5682227753418909384712) (lf 53332287348809) (lf 53332287348809)) (node (lf 3359035) (lf 999903583229689918) (lf 3359035) (lf 3359035)) (lf 704552))) (node (node (node (lf 13221666949) (lf 1144008871808548908) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 1117015860944126048) (lf 12953526455) (lf 12953526455)) (node (lf 13208400238163494748198) (lf 7231817308207136849932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359103)) (node (node (lf 954848892909928580) (lf 17046683734) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 2056439) (lf 8191102048734865047574) (lf 2056439) (lf 2056439)) (lf 15033491552)) (node (node (lf 2885984291) (lf 9150485882748046737466) (lf 2885984291) (lf 2885984291)) (node (lf 5033730061) (lf 134702523793446) (lf 5033730061) (lf 5033730061)) (node (lf 14093884496544902529118) (lf 7453250307880231714852) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144039659006836836)) (node (node (lf 95119232770189) (lf 8486511190180933402696) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885001) (lf 6493929528659879837704) (lf 16711885001) (lf 16711885001)) (node (lf 3457353) (lf 8781623061066245931070) (lf 3457353) (lf 3457353)) (lf 116554004594728))) (node (node (node (lf 1400971) (lf 125356540198966) (lf 1400971) (lf 1400971)) (node (lf 9224227824150619963546) (lf 1130488177992351752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711983305) (lf 7969732107153134878732) (lf 16711983305) (lf 16711983305)) (lf 85771235803164)) (node (node (lf 14564139145) (lf 15435907174) (lf 14564139145) (lf 14564139145)) (node (lf 125908377215173) (lf 1103512760656707606) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007253) (lf 972862187813208090) (lf 2007253) (lf 2007253)) (lf 100064887128118)) (node (node (lf 125905692565667) (lf 9371981919621785370682) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151123) (lf 1103490772168654896) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 7453250308979743342630) (lf 3227907) (lf 3227907)) (lf 10469687324)) (node (node (lf 12819226795) (lf 1144030862041071700) (lf 12819226795) (lf 12819226795)) (node (lf 6510338135) (lf 7231862342004387381256) (lf 6510338135) (lf 6510338135)) (lf 3359067) (lf 136347495645224)))) (node (node (node (node (lf 1161964990027153412) (lf 7379535393577343860780) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550856883) (lf 1035953265466703958) (lf 12550856883) (lf 12550856883)) (node (lf 15101296856) (lf 7969849198544423469064) (lf 15101296856) (lf 15101296856)) (lf 3391851)) (node (node (lf 1695879) (lf 125357211287616) (lf 1695879) (lf 1695879)) (node (lf 140200686117039) (lf 1130525561388253192) (lf 140200686117039) (lf 140200686117039)) (node (lf 69826438324327) (lf 7231817312605183361044) (lf 69826438324327) (lf 69826438324327)) (lf 125353654517800)) (node (node (lf 1279038238836817932) (lf 9371846809433940754486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4899528773) (lf 138000118136864) (lf 4899528773) (lf 4899528773)) (node (lf 1693419988264583256) (lf 101166210138144) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1117002668079775816)) (node (node (lf 26940786647049) (lf 1008911876761583680) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834291348) (lf 1103492972534120516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3457321) (lf 891813892698193962) (lf 3457321) (lf 3457321)) (lf 9371954881531346681884))) (node (node (node (lf 872488965) (lf 954857684774584364) (lf 872488965) (lf 872488965)) (node (lf 105015777091735) (lf 1144039658134208602) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789637) (lf 7305577262904345001996) (lf 15369789637) (lf 15369789637)) (lf 3473785)) (node (node (lf 12013723795) (lf 123159530176596) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 1103503963892465676) (lf 106115691389105) (lf 106115691389105)) (node (lf 974931) (lf 693636808134836246) (lf 974931) (lf 974931)) (lf 12214919222)) (node (node (lf 778273) (lf 7379562422871689527354) (lf 778273) (lf 778273)) (node (lf 119310502109321) (lf 1130500274499485732) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056429) (lf 972886377069330464) (lf 2056429) (lf 2056429)) (lf 123154631229530)) (node (node (lf 26941055131685) (lf 1008916274136924232) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769429) (lf 6493884492663606050824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522875) (lf 972885284000301124) (lf 3522875) (lf 3522875)) (lf 15435874344))) (node (node (node (lf 1237127) (lf 1026915280154820652) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 1117018059967381604) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 747674506507845644) (lf 16040911015) (lf 16040911015)) (lf 3473791)) (node (node (lf 1252047979033059346) (lf 868442) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 14161633475) (lf 1103473178237517846) (lf 14161633475) (lf 14161633475)) (node (lf 2056419) (lf 7305793441184017317910) (lf 2056419) (lf 2056419)) (lf 15436144742)) (node (node (lf 12013838499) (lf 9150539925943575281722) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 140204310388959) (lf 7305703376888051138596) (lf 140204310388959) (lf 140204310388959)) (lf 139647305891946)) (node (node (lf 103915460010125) (lf 8486529204579442917448) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844703002698) (lf 6272586614173472079880) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178833) (lf 8781623064364780814404) (lf 3178833) (lf 3178833)) (lf 1035944469373550632))) (node (node (node (lf 1206988891270258692) (lf 139650191573046) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12685107373) (lf 1130493675550572552) (lf 12685107373) (lf 12685107373)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459)) (lf 1035913685531148316)) (node (node (lf 972878684649324680) (lf 17046683754) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026930679425286276) (lf 1103472078994309146) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147479) (lf 828752501724708890) (lf 8121147479) (lf 8121147479)) (lf 102263910383674)) (node (node (lf 1026915284114751620) (lf 8265042170506912530496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567)) (lf 136349911810076)) (node (node (lf 16040583343) (lf 1117009263874228308) (lf 16040583343) (lf 16040583343)) (node (lf 15034212558) (lf 7010510420318724866056) (lf 15034212558) (lf 15034212558)) (lf 3490139) (lf 136347495776296)))) (node (node (node (node (lf 1335429) (lf 837764095804915756) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 1117019159478976598) (lf 12550824083) (lf 12550824083)) (node (lf 6913024035) (lf 7453376393276635529224) (lf 6913024035) (lf 6913024035)) (lf 3285391)) (node (node (lf 11879456909) (lf 139650862661696) (lf 11879456909) (lf 11879456909)) (node (lf 864796144299327662) (lf 1130488178260787212) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 17114718383) (lf 747678904554356756) (lf 17114718383) (lf 17114718383)) (lf 139647037456424)) (node (node (lf 121506572230797) (lf 1035927976699150390) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899528713) (lf 138001460477984) (lf 4899528713) (lf 4899528713)) (node (lf 16712130745) (lf 891806189405683744) (lf 16712130745) (lf 16712130745)) (lf 1008922873824018516)) (node (node (lf 58827831877675) (lf 1035933474525855808) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834326425623) (lf 1103503967784779846) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457325) (lf 972878686393663536) (lf 3457325) (lf 3457325)) (lf 1116978477548781596))) (node (node (node (lf 9463472261) (lf 9150539918246993887276) (lf 9463472261) (lf 9463472261)) (node (lf 105015642841239) (lf 139646433312858) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003074083391570215076) (lf 7305586270103599759372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3219847)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 106115624304816) (lf 1103472078591655956) (lf 106115624304816) (lf 106115624304816)) (node (lf 811091) (lf 891795194289324054) (lf 811091) (lf 811091)) (lf 12886007872)) (node (node (lf 516119) (lf 8486367067296275890234) (lf 516119) (lf 516119)) (node (lf 1663051) (lf 1103489671851704356) (lf 1663051) (lf 1663051)) (node (lf 2007261) (lf 828753601907441700) (lf 2007261) (lf 2007261)) (lf 139647037456474)) (node (node (lf 26941055082509) (lf 1117002666804428872) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691900407449987498056) (lf 666607513789169672) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3440961) (lf 999907981276201030) (lf 3440961) (lf 3440961)) (lf 900822184887795752))) (node (node (node (lf 145138219294724) (lf 1144008871808679980) (lf 145138219294724) (lf 145138219294724)) (node (lf 11585104751532957909034) (lf 1144040757645885542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870067985174806694) (lf 882782497342226444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774704907143184412)) (node (node (lf 12416376981) (lf 126458870415456) (lf 12416376981) (lf 12416376981)) (node (lf 4899512387) (lf 1130507970141470742) (lf 4899512387) (lf 4899512387)) (node (lf 1859763) (lf 8191327228716233981974) (lf 1859763) (lf 1859763)) (lf 16644137080)) (node (node (lf 15235080355) (lf 1116994970223067194) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 1103503965637296166) (lf 16040845519) (lf 16040845519)) (node (lf 1148555360443678942) (lf 909828290805055524) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1116978477548240924)) (node (node (lf 8707655931444491223180) (lf 9150620998433449492552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101305045) (lf 792708304429383688) (lf 15101305045) (lf 15101305045)) (node (lf 3391829) (lf 8781623065464292442182) (lf 3391829) (lf 3391829)) (lf 6040502312))) (node (node (node (lf 6346382602072256233604) (lf 12482953274) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992669) (lf 1103478674856214536) (lf 12684992669) (lf 12684992669)) (node (lf 109412288176132714901618730) (lf 891813890684928012) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 1144000076588236828)) (node (node (lf 50031738724379) (lf 837769592020877366) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 134702523695130) (lf 1630279) (lf 1630279)) (node (lf 8523800631) (lf 7453232287984164061210) (lf 8523800631) (lf 8523800631)) (lf 1035933476472012864)) (node (node (lf 56628540153895) (lf 9150485886046581620800) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308434414017740820) (lf 138001998348358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 972878685722574886) (lf 3227913) (lf 3227913)) (lf 9150449837458353291292)) (node (node (lf 167129056116776) (lf 1026937270387376212) (lf 167129056116776) (lf 167129056116776)) (node (lf 17047478478) (lf 8191102041038283653128) (lf 17047478478) (lf 17047478478)) (lf 3375461) (lf 109962706092076)))) (node (node (node (node (lf 1597575) (lf 8486367059599694495788) (lf 1597575) (lf 1597575)) (node (lf 34638307581975) (lf 1026943867054456922) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 3424627)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (node (lf 1144019321196298414) (lf 1103473177566429196) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16040960177) (lf 882786895388737556) (lf 16040960177) (lf 16040960177)) (lf 837764098019508268)) (node (node (lf 990878240020267148) (lf 8412724203990356328502) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 138002265882656) (lf 48933166948361) (lf 48933166948361)) (node (lf 1040507) (lf 118759604551712) (lf 1040507) (lf 1040507)) (lf 123154362794070)) (node (node (lf 102816082665643) (lf 954873078205808712) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 1103503968992739416) (lf 1777753) (lf 1777753)) (node (lf 3359031) (lf 7969903263730184568880) (lf 3359031) (lf 3359031)) (lf 12214255656))) (node (node (node (lf 10000375941) (lf 1026915279752085548) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 9150612004428334268512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65428391780423) (lf 6272586616372495335436) (lf 65428391780423) (lf 65428391780423)) (lf 3441021)) (node (node (lf 117108525670547) (lf 15301640278) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 138001058529300) (lf 5033746499) (lf 5033746499)) (node (lf 2023669) (lf 828752501456273430) (lf 2023669) (lf 2023669)) (lf 1106006)) (node (node (lf 6510092321) (lf 900822186095870010) (lf 6510092321) (lf 6510092321)) (node (lf 13624688778) (lf 1103503965503078436) (lf 13624688778) (lf 13624688778)) (node (lf 1810621) (lf 6494019616045590200356) (lf 1810621) (lf 1810621)) (lf 1117015861950873696)) (node (node (lf 11068532859376786243596) (lf 109958277054536) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14564368585) (lf 675614713043927048) (lf 14564368585) (lf 14564368585)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591)) (lf 954873077803057192))) (node (node (node (lf 13490069641) (lf 116560447045686) (lf 13490069641) (lf 13490069641)) (node (lf 105015911211163) (lf 134704670924888) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892553) (lf 6272631652368769122316) (lf 1892553) (lf 1892553)) (lf 900805696709787676)) (node (node (lf 14564139159) (lf 126459138850916) (lf 14564139159) (lf 14564139159)) (node (lf 55531042054213) (lf 1130514567211335702) (lf 55531042054213) (lf 55531042054213)) (node (lf 958565) (lf 101165404782618) (lf 958565) (lf 958565)) (lf 100064618528822)) (node (node (lf 1351717) (lf 9371954898024021098554) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (node (lf 9408965512754617893054) (lf 7969885242734605287460) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 9150359765465805717532)) (node (node (lf 11879702699) (lf 116554273046612) (lf 11879702699) (lf 11879702699)) (node (lf 1826911) (lf 972852292208558088) (lf 1826911) (lf 1826911)) (lf 3359063) (lf 136347495612456))) (node (node (node (lf 774704907278172292) (lf 126456320278586) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 69823350956091) (lf 1103489669972656136) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315742765) (lf 7969885229540465754124) (lf 7315742765) (lf 7315742765)) (lf 100064618266664)) (node (node (lf 102265051635850) (lf 7379562420672666271798) (lf 102265051635850) (lf 102265051635850)) (node (lf 1468229558448218178) (lf 1103489671180615706) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 17114800375) (lf 999900282681540634) (lf 17114800375) (lf 17114800375)) (lf 109960223178824)) (node (node (lf 819750800901554310) (lf 954868681233039424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510599237829) (lf 134705074077790) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301)) (lf 1116978477548617756)) (node (node (lf 106114751766673) (lf 9372062998708729348180) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338081) (lf 828759097586614280) (lf 6510338081) (lf 6510338081)) (lf 3506533) (lf 123156845821996))))) (node (node (node (node (node (lf 548869) (lf 139649520484396) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 1026943867054456918) (lf 1466419) (lf 1466419)) (node (lf 123709958095064) (lf 891813890416492552) (lf 123709958095064) (lf 123709958095064)) (lf 3457383)) (node (node (lf 1433739) (lf 12885606464) (lf 1433739) (lf 1433739)) (node (lf 106115691405495) (lf 1130514566271811592) (lf 106115691405495) (lf 106115691405495)) (node (lf 1941677) (lf 6272586620770541846548) (lf 1941677) (lf 1941677)) (lf 9060401192)) (node (node (lf 18143888236557) (lf 864791191127326774) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177416278150) (lf 1130534358689366042) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781943) (lf 882795691481792544) (lf 16577781943) (lf 16577781943)) (lf 1026930675532202056)) (node (node (lf 26940786663461) (lf 1144019866924793920) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406036) (lf 1103500668712976446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195173) (lf 8191327237512327004198) (lf 3195173) (lf 3195173)) (lf 1116978477548650524))) (node (node (node (lf 1597587) (lf 8412616112101741101100) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503480342) (lf 1035953265466703962) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 13134604253569890156580) (lf 6272559594774731063308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408249)) (node (node (lf 12013707411) (lf 139651399532616) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 1103490769752735756) (lf 175926222913568) (lf 175926222913568)) (node (lf 958515) (lf 7305658332095684329492) (lf 958515) (lf 958515)) (lf 94567328989228)) (node (node (lf 270363) (lf 9150620988537844842550) (lf 270363) (lf 270363)) (node (lf 14564270279) (lf 1103473179177041956) (lf 14564270279) (lf 14564270279)) (node (lf 2056379) (lf 909834881834975264) (lf 2056379) (lf 2056379)) (lf 136348502523990)) (node (node (lf 837764100167843978) (lf 9150539933640156676168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526963769431) (lf 630578716770140168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391803) (lf 1071961177267748926) (lf 3391803) (lf 3391803)) (lf 737320))) (node (node (node (lf 13221798021) (lf 8412724198492798189612) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 1144037459111002208) (lf 136902151184567) (lf 136902151184567)) (node (lf 13208400242012120989734) (lf 7305604284502109274124) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3383707)) (node (node (lf 1237015) (lf 15033172058) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 134700240994326) (lf 13624729795) (lf 13624729795)) (node (lf 2023651) (lf 7305676347593705472022) (lf 2023651) (lf 2023651)) (lf 15033524320)) (node (node (lf 2886000675) (lf 9371846811632964010042) (lf 2886000675) (lf 2886000675)) (node (lf 565261) (lf 101166210834470) (lf 565261) (lf 565261)) (node (lf 14093884496544902529086) (lf 7969759141945038684196) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 126453166194790)) (node (node (lf 97318390243469) (lf 1008916274808094792) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867454554312) (lf 7231799291609604079624) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211)) (lf 116554273030184))) (node (node (node (lf 1663115) (lf 126456051843126) (lf 1663115) (lf 1663115)) (node (lf 9224218816401005428890) (lf 134699301470216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2040009) (lf 6272640659568023879692) (lf 2040009) (lf 2040009)) (lf 85771235835932)) (node (node (lf 101165137297544) (lf 136354877866086) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377182341) (lf 1130534358420930582) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023543) (lf 999883785980084250) (lf 2023543) (lf 2023543)) (lf 1144014369970962486)) (node (node (lf 125905692565637) (lf 1116994970223198266) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163)) (lf 10469720092)) (node (node (lf 16040452267) (lf 1008922871206723668) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451415) (lf 7305649318299359805448) (lf 69825364451415) (lf 69825364451415)) (lf 3391835) (lf 1026943867054456872)))) (node (node (node (node (lf 1106053) (lf 837764094731173932) (lf 1106053) (lf 1106053)) (node (lf 12282388643) (lf 125351439925334) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (node (lf 140200551866551) (lf 1130484879725854732) (lf 140200551866551) (lf 140200551866551)) (node (lf 201219084509286) (lf 7305604288900155785236) (lf 201219084509286) (lf 201219084509286)) (lf 126452897726504)) (node (node (lf 86322065875085) (lf 8486457137089800208438) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 16443179040) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161204) (lf 882796790993436704) (lf 206716307161204) (lf 206716307161204)) (lf 1144024265575612488)) (node (node (lf 1333091880732508196) (lf 9150593972437638709312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 52232775721031) (lf 1103500669115629636) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522857) (lf 909828291207708714) (lf 3522857) (lf 3522857)) (lf 8486529180390187106332))) (node (node (node (lf 1409359877) (lf 954857685043019820) (lf 1409359877) (lf 1409359877)) (node (lf 135802505339063) (lf 126450951569498) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789605) (lf 7969660049559096819724) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (node (lf 106115557171377) (lf 1103466581033435156) (lf 106115557171377) (lf 106115557171377)) (node (lf 974899) (lf 828747003898052630) (lf 974899) (lf 974899)) (lf 12214951990)) (node (node (lf 221207) (lf 7822284280641524072506) (lf 221207) (lf 221207)) (node (lf 13490495625) (lf 134702523777060) (lf 13490495625) (lf 13490495625)) (node (lf 2056413) (lf 999907975236206624) (lf 2056413) (lf 2056413)) (lf 9329000538)) (node (node (lf 26941055131661) (lf 1026930672914841672) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865737) (lf 7305541231908302716936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 999906881764573252) (lf 3350935) (lf 3350935)) (lf 868392))) (node (node (node (lf 1368199) (lf 9150611975841031946284) (lf 1368199) (lf 1368199)) (node (lf 1531963) (lf 1144039658134257764) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 765688905285763084) (lf 16577781959) (lf 16577781959)) (lf 3506559)) (node (node (lf 12282159251) (lf 16643981402) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 1130496975025029142) (lf 15235375299) (lf 15235375299)) (node (lf 2056403) (lf 7453367393773962166294) (lf 2056403) (lf 2056403)) (lf 1106026)) (node (node (lf 15235063971) (lf 9371900854828492554298) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 1130512369261789222) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388927) (lf 7969786163542802956324) (lf 140204310388927) (lf 140204310388927)) (lf 1144050653854679160)) (node (node (lf 130303739076749) (lf 1026930673317609544) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765696389844703002650) (lf 738665108095631368) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244369) (lf 8781650085962545086532) (lf 3244369) (lf 3244369)) (lf 116555346772008))) (node (node (node (lf 95117487743109) (lf 105565599039546) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685107357) (lf 1103473177297993736) (lf 12685107357) (lf 12685107357)) (node (lf 109412288176133265261609034) (lf 7969759128750899150860) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771235967004)) (node (node (lf 118759605059720) (lf 139654620758136) (lf 118759605059720) (lf 118759605059720)) (node (lf 8412670170696942895236) (lf 1130494776270176282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121147447) (lf 7231862351899992031258) (lf 8121147447) (lf 8121147447)) (lf 1116994971498381370)) (node (node (lf 125355399856260) (lf 8412616123096857378880) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972254741) (lf 134702926594110) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707)) (lf 139648446742556)) (node (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 17047486687) (lf 7231871349203642138632) (lf 17047486687) (lf 17047486687)) (lf 3440993) (lf 139646433312808)))) (node (node (node (node (lf 1597573) (lf 7379562415175108132908) (lf 1597573) (lf 1597573)) (node (lf 837769598262853778) (lf 1144040757645852758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15504023779) (lf 7969885227341442498568) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 11879456905) (lf 116561655005256) (lf 11879456905) (lf 11879456905)) (node (lf 1144019871287689398) (lf 134699569905676) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 140203773452495) (lf 765693303332274196) (lf 140203773452495) (lf 140203773452495)) (lf 11543830572)) (node (node (lf 103914386137229) (lf 1116992771199778870) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 134703328296992) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711884985) (lf 972870983906312224) (lf 16711884985) (lf 16711884985)) (lf 1008922874092453972)) (node (node (lf 1342104577746755618) (lf 9371981922920320254016) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 52232641372183) (lf 1130525565549002822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861)) (lf 1144000075715657756))) (node (node (node (lf 10000343173) (lf 94564040491052) (lf 10000343173) (lf 10000343173)) (node (lf 105015642742935) (lf 1144050653250650202) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 10182981046450943836164) (lf 139652204838996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624272048) (lf 1103473178103300116) (lf 106115624272048) (lf 106115624272048)) (node (lf 811059) (lf 972859988789952534) (lf 811059) (lf 811059)) (lf 13422878792)) (node (node (lf 778263) (lf 864793390150582330) (lf 778263) (lf 778263)) (node (lf 7181393995) (lf 1103490771363348516) (lf 7181393995) (lf 7181393995)) (node (lf 2007229) (lf 7305658340891777351716) (lf 2007229) (lf 2007229)) (lf 139647305891930)) (node (node (lf 59926403915789) (lf 1144024264971305032) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709622493385) (lf 7231790284410349322248) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522881) (lf 972888582535184458) (lf 3522881) (lf 3522881)) (lf 954865381221548072))) (node (node (node (lf 145140366778372) (lf 9372062976718496792620) (lf 145140366778372) (lf 145140366778372)) (node (lf 11585104751532957909018) (lf 9372063008604333998182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 891789696731185164) (lf 1892581) (lf 1892581)) (lf 10470088732)) (node (node (lf 14563860629) (lf 15033253984) (lf 14563860629) (lf 14563860629)) (node (lf 6778560579) (lf 1103489670912180246) (lf 6778560579) (lf 6778560579)) (node (lf 1728691) (lf 738675003700281370) (lf 1728691) (lf 1728691)) (lf 17046757502)) (node (node (lf 12013887651) (lf 8486511182484352008250) (lf 12013887651) (lf 12013887651)) (node (lf 1071978770998051014) (lf 1130525563401519142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1148555360443678910) (lf 972878685588357156) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 94568469331996)) (node (node (lf 8707709976289488486540) (lf 1117002666804592712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101304989) (lf 101164196823048) (lf 15101304989) (lf 15101304989)) (node (lf 3424597) (lf 8191327257303536304202) (lf 3424597) (lf 3424597)) (lf 123151745466408))) (node (node (node (lf 702640716170477700) (lf 12482986042) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864795044787617948) (lf 1130500272620437512) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1941613) (lf 909828289194442764) (lf 1941613) (lf 1941613)) (lf 94567328481320)) (node (node (lf 6107389979) (lf 8412553067204515938358) (lf 6107389979) (lf 6107389979)) (node (lf 56630687899719) (lf 138001058578458) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798679) (lf 6494019610548032061466) (lf 7986798679) (lf 7986798679)) (lf 105562176831552)) (node (node (lf 1324087979945549858) (lf 9371846814931498893376) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119311307530437) (lf 134703731900490) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681)) (lf 9150485866255372320796)) (node (node (lf 167130062790696) (lf 9150611997831264501844) (lf 167130062790696) (lf 167130062790696)) (node (lf 1843297) (lf 8781397851398063046664) (lf 1843297) (lf 1843297)) (lf 3391845) (lf 116559775957036)))) (node (node (node (node (lf 1204363) (lf 864785693569187884) (lf 1204363) (lf 1204363)) (node (lf 11437260579116744491030) (lf 1035951066443415642) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1035953273856082082) (lf 5682263784414951669772) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473779)) (node (node (lf 3422724115) (lf 125357748158536) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1130496974353940492) (lf 1581121) (lf 1581121)) (node (lf 1958065) (lf 891794094777696276) (lf 1958065) (lf 1958065)) (lf 94567328858156)) (node (node (lf 990895282651873428) (lf 9150593966940080570422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5973286921) (lf 134704670638112) (lf 5973286921) (lf 5973286921)) (node (lf 1007723) (lf 891817184522125344) (lf 1007723) (lf 1007723)) (lf 123154631229526)) (node (node (lf 102815948431523) (lf 8265096218100487585864) (lf 102815948431523) (lf 102815948431523)) (node (lf 53332287348821) (lf 1103512765488545886) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408183) (lf 8191327243009885143088) (lf 3408183) (lf 3408183)) (lf 12885426216))) (node (node (node (lf 11074117765) (lf 1035922479141044268) (lf 11074117765) (lf 11074117765)) (node (lf 9076626847213796245654) (lf 9371972933313251541088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 6493947545257412608012) (lf 61029808136231) (lf 61029808136231)) (lf 3473789)) (node (node (lf 10537312389) (lf 15435874390) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 1103489670777962516) (lf 13356277955) (lf 13356277955)) (node (lf 2007267) (lf 828753600967917590) (lf 2007267) (lf 2007267)) (lf 1138774)) (node (node (lf 53330676293661) (lf 8412616119798322495546) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263322349706) (lf 1130496976098770982) (lf 113263322349706) (lf 113263322349706)) (node (lf 1126034063100707004) (lf 828755800930730020) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1144037459715145824)) (node (node (lf 97318390292645) (lf 1117002666804461640) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711885013) (lf 6051207670890045292552) (lf 16711885013) (lf 16711885013)) (node (lf 3227975) (lf 7969876249829001691198) (lf 3227975) (lf 3227975)) (lf 1008916274136809512))) (node (node (node (lf 900799099506311300) (lf 12214517814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816351084699) (lf 1103458883646619656) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711999689) (lf 7231862344203410636812) (lf 16711999689) (lf 16711999689)) (lf 954848891969896476)) (node (node (lf 12416360585) (lf 15301689444) (lf 12416360585) (lf 12416360585)) (node (lf 6778691653) (lf 1103500666028621846) (lf 6778691653) (lf 6778691653)) (node (lf 958549) (lf 855768595756744730) (lf 958549) (lf 958549)) (lf 100064886964278)) (node (node (lf 55528357437477) (lf 1026922976736215098) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 1130512369530224682) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 8191246171619522560036) (lf 3162371) (lf 3162371)) (lf 100066027552796)) (node (node (lf 11879702695) (lf 1008922871206690900) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034775) (lf 6272631650169745866760) (lf 53332690034775) (lf 53332690034775)) (lf 3424599) (lf 139646433148968))) (node (node (node (lf 1187979) (lf 12483117114) (lf 1187979) (lf 1187979)) (node (lf 69823350956087) (lf 1130511267736879112) (lf 69823350956087) (lf 69823350956087)) (node (lf 893029) (lf 8191327223218675843084) (lf 893029) (lf 893029)) (lf 100064886702120)) (node (node (lf 837755303000948874) (lf 7822284278442500816950) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 113812943986883) (lf 1130512368456482842) (lf 113812943986883) (lf 113812943986883)) (node (lf 16712130791) (lf 8191327230915257237530) (lf 16712130791) (lf 16712130791)) (lf 109960491614280)) (node (node (lf 1035923583015338118) (lf 9150539929242110165056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237781) (lf 138003608961118) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195157) (lf 7969876236634862157862) (lf 3195157) (lf 3195157)) (lf 1008892084881145884)) (node (node (lf 12953460909) (lf 125351037190230) (lf 12953460909) (lf 12953460909)) (node (lf 6510288929) (lf 7231916385199915925512) (lf 6510288929) (lf 6510288929)) (lf 3539301) (lf 125355869110316))))) (node (node (node (node (node (lf 286739) (lf 7822239236948668891180) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 1117015860944044118) (lf 3959873587) (lf 3959873587)) (node (lf 15101313244) (lf 909828288926007304) (lf 15101313244) (lf 15101313244)) (lf 3539303)) (node (node (lf 1695883) (lf 12885639232) (lf 1695883) (lf 1695883)) (node (lf 140200686117051) (lf 1103500665089097736) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906676909) (lf 828747003763834900) (lf 15906676909) (lf 15906676909)) (lf 9328869416)) (node (node (lf 15944730714125) (lf 8412616117599299239990) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 134701180551200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144050661371723958) (lf 891802890870751264) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035937874518523976)) (node (node (lf 22542605918217) (lf 105560230543424) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 1130525565012131902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407)) (lf 8486511165991677591580))) (node (node (node (lf 1597603) (lf 900814490588217388) (lf 1597603) (lf 1597603)) (node (lf 105015777091763) (lf 125351439925338) (lf 105015777091763) (lf 105015777091763)) (node (lf 107598678076771388835266596) (lf 828743704692031500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424633)) (node (node (lf 14161191059) (lf 14227783764) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 1103492968776024076) (lf 106115691421881) (lf 106115691421881)) (node (lf 1007735) (lf 7305793440084505690132) (lf 1007735) (lf 1007735)) (lf 1116987274916986924)) (node (node (lf 270359) (lf 9371981917422762115126) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 1130494776941264932) (lf 13490512009) (lf 13490512009)) (node (lf 1007725) (lf 972885277557686304) (lf 1007725) (lf 1007725)) (lf 136348770959446)) (node (node (lf 837765199679471754) (lf 9371900862525073948744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526426882121) (lf 6051162634893771505672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440955) (lf 891820490707484740) (lf 3440955) (lf 3440955)) (lf 15033172008))) (node (node (node (lf 7231862348606289805445) (lf 1008900881645305900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16711622839) (lf 9372063005305799114848) (lf 16711622839) (lf 16711622839)) (node (lf 15504007335) (lf 7969687071156861091852) (lf 15504007335) (lf 15504007335)) (lf 3408255)) (node (node (lf 47832446984211) (lf 15301640282) (lf 47832446984211) (lf 47832446984211)) (node (lf 14161600707) (lf 137998775877654) (lf 14161600707) (lf 14161600707)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635)) (lf 15301927012)) (node (node (lf 11208532131) (lf 8412670162993851039802) (lf 11208532131) (lf 11208532131)) (node (lf 1495254454881517580) (lf 138001058676774) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 14093884496544902398014) (lf 8781415881189735350308) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144040758250029158)) (node (node (lf 103915728511117) (lf 9150593976835685220424) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457357) (lf 8191246189211708604484) (lf 3457357) (lf 3457357)) (lf 1008922871206674472))) (node (node (node (lf 1155085) (lf 12214681654) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 137997836353544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354878750920) (lf 828753600296828940) (lf 136354878750920) (lf 136354878750920)) (lf 1008892087498440732)) (node (node (lf 118757323341960) (lf 139653412798566) (lf 118757323341960) (lf 118757323341960)) (node (lf 1026937276696404162) (lf 134700509429786) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523817079) (lf 6272631660065350516762) (lf 8523817079) (lf 8523817079)) (lf 1026922978950807610)) (node (node (lf 94569074278532) (lf 1144016568390074426) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 1103500667773452336) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251)) (lf 125354795368476)) (node (node (lf 12819226791) (lf 1026937269984641108) (lf 12819226791) (lf 12819226791)) (node (lf 8523604059) (lf 7969732104954111623176) (lf 8523604059) (lf 8523604059)) (lf 3440987) (lf 1117015860944044072)))) (node (node (node (node (lf 1138821) (lf 8264979109117012951084) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1117018059967332438) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 7969876220142187741192) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 927837190414745734) (lf 12885770304) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 140200551866543) (lf 1103464381473275916) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114718439) (lf 7969687075554907602964) (lf 17114718439) (lf 17114718439)) (lf 9329000488)) (node (node (lf 121506572230805) (lf 9371900852629469298742) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 16845832224) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264583256) (lf 891803990382395424) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 116557292945492)) (node (node (lf 1333091880732491784) (lf 1026926275271098432) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 52232775720983) (lf 1103512763743715396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162411) (lf 891813893100847152) (lf 3162411) (lf 3162411)) (lf 1026906484061798428))) (node (node (node (lf 2483101701) (lf 8412670155297269645356) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 1117019159478976602) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676901) (lf 5682272791614206427148) (lf 15906676901) (lf 15906676901)) (lf 3539321)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (node (lf 869299194305118384) (lf 1130488178797658132) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007715) (lf 7305604289999667413014) (lf 1007715) (lf 1007715)) (lf 12483354682)) (node (node (lf 516123) (lf 864793388808405050) (lf 516123) (lf 516123)) (node (lf 14564270217) (lf 101166076616740) (lf 14564270217) (lf 14564270217)) (node (lf 2056381) (lf 999917870841004064) (lf 2056381) (lf 2056381)) (lf 136348502523994)) (node (node (lf 24741897609229) (lf 1035937872303800392) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 5534689829625983565832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375425) (lf 909835988728627270) (lf 3375425) (lf 3375425)) (lf 16643981352))) (node (node (node (lf 1630343) (lf 9371972904725949218860) (lf 1630343) (lf 1630343)) (node (lf 34638576050203) (lf 9372063007504822370404) (lf 34638576050203) (lf 34638576050203)) (node (lf 15503777959) (lf 101164465258508) (lf 15503777959) (lf 15503777959)) (lf 3539327)) (node (node (lf 100065692762246) (lf 17046683738) (lf 100065692762246) (lf 100065692762246)) (node (lf 8338874188302428700867) (lf 134702523662358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056371) (lf 7969885235038023893014) (lf 2056371) (lf 2056371)) (lf 1138794)) (node (node (lf 11476983971) (lf 1116994970223034426) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 1103492970520854566) (lf 14966972615) (lf 14966972615)) (node (lf 140204310257855) (lf 882806693040783396) (lf 140204310257855) (lf 140204310257855)) (lf 10469310492)) (node (node (lf 6936768500368374268044) (lf 9150611991234194735176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12765696389844702937114) (lf 747672307484590088) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3342673) (lf 8191264204709729747014) (lf 3342673) (lf 3342673)) (lf 1117009263874179112))) (node (node (node (lf 95118293082253) (lf 109963645616186) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953559213) (lf 747672313188892680) (lf 12953559213) (lf 12953559213)) (node (lf 109412288176133265261609002) (lf 7969786150348663422988) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1116978478555529244)) (node (node (lf 118759605043336) (lf 7379535399074901999670) (lf 118759605043336) (lf 118759605043336)) (node (lf 1026937276495052932) (lf 1130496975293464602) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523800679) (lf 6272640667264605274138) (lf 8523800679) (lf 8523800679)) (lf 900825487650652224)) (node (node (lf 125355869642884) (lf 8486403099391829803072) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308436063486623812) (lf 134703329247300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761)) (lf 8264961085922410414108)) (node (node (lf 35737416605737) (lf 9150593983432754987092) (lf 35737416605737) (lf 35737416605737)) (node (lf 139653010940110) (lf 7305658325498614562824) (lf 139653010940110) (lf 139653010940110)) (lf 3490145) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 8265006130714777223212) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 136347495776342) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 96766755176584) (lf 13422477384) (lf 96766755176584) (lf 96766755176584)) (node (lf 1144019871287689390) (lf 137998104789004) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144045712428351662) (lf 101165002129428) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11543863340)) (node (node (lf 121506572181645) (lf 1144014369366655030) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286981) (lf 134703462531104) (lf 5973286981) (lf 5973286981)) (node (lf 1121531563521802424) (lf 891809487940616224) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117009264881107028)) (node (node (lf 1342130966025822242) (lf 1116998268758081600) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 103367511432038939215151174) (lf 1103512763877933126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178801) (lf 7969876242132420296752) (lf 3178801) (lf 3178801)) (lf 9372062967922403770396))) (node (node (node (lf 11074084997) (lf 1026915279752052780) (lf 11074084997) (lf 11074084997)) (node (lf 135802505322647) (lf 8486529217773582450784) (lf 135802505322647) (lf 135802505322647)) (node (lf 61029808365639) (lf 6051225687487578062860) (lf 61029808365639) (lf 61029808365639)) (lf 3391869)) (node (node (lf 10537312403) (lf 737366) (lf 10537312403) (lf 10537312403)) (node (lf 106115490054320) (lf 1103478675661520916) (lf 106115490054320) (lf 106115490054320)) (node (lf 679987) (lf 999881586956828694) (lf 679987) (lf 679987)) (lf 14228185172)) (node (node (lf 778303) (lf 7822320309438543102010) (lf 778303) (lf 778303)) (node (lf 1486246157188948034) (lf 1103492970386636836) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1941725) (lf 7969741127546529169444) (lf 1941725) (lf 1941725)) (lf 1035951068658057312)) (node (node (lf 11068532859376786292772) (lf 1008916274136957000) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136904298930389) (lf 7305577260705321746440) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 1071967774337515594) (lf 3547567) (lf 3547567)) (lf 102261695397928))) (node (node (node (lf 1188989886728839172) (lf 105565330604086) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015911276715) (lf 1144050653250650218) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711999717) (lf 909804095509102604) (lf 16711999717) (lf 16711999717)) (lf 10470121500)) (node (node (lf 12416376969) (lf 136354475212896) (lf 12416376969) (lf 12416376969)) (node (lf 5704851525) (lf 1103490770423824406) (lf 5704851525) (lf 5704851525)) (node (lf 9224480056518695862450) (lf 747682203089240090) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837769595577647158)) (node (node (lf 15235113123) (lf 1008908578226700346) (lf 15235113123) (lf 15235113123)) (node (lf 794697) (lf 1103512761730449446) (lf 794697) (lf 794697)) (node (lf 1148555360443547838) (lf 7305793448880598712356) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 774704903854850076)) (node (node (lf 8707709974640019669132) (lf 1144024264971468872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832803997) (lf 882780298318970888) (lf 14832803997) (lf 14832803997)) (lf 3473749) (lf 125351037157416))) (node (node (node (lf 774698310208405636) (lf 123157785346106) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564735) (lf 134702523547656) (lf 1564735) (lf 1564735)) (node (lf 7315742821) (lf 972878683977744396) (lf 7315742821) (lf 7315742821)) (lf 1105960)) (node (node (lf 102814874558611) (lf 8486340043499488362550) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687883331) (lf 1103486372645683226) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647)) (lf 1116998269764829248)) (node (node (lf 1324114368224616482) (lf 954868680159297600) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121510330785989) (lf 138002266783818) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 1071957877524906022) (lf 3293449) (lf 3293449)) (lf 954848888949997596)) (node (node (lf 11879702701) (lf 9150621005030519259220) (lf 11879702701) (lf 11879702701)) (node (lf 6510338137) (lf 6494019600652427411464) (lf 6510338137) (lf 6510338137)) (lf 3424613) (lf 11543429164)))) (node (node (node (node (lf 1335435) (lf 7822320301741961707564) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578662) (lf 123152416637018) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 666609712812425228) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (node (lf 35738356162593) (lf 134702523580428) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941681) (lf 972858889278324756) (lf 1941681) (lf 1941681)) (lf 1008900883591462956)) (node (node (lf 990895282651873420) (lf 8486529194683838267446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12101460469257547055112) (lf 134705073340448) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1007707) (lf 972881979022753824) (lf 1007707) (lf 1007707)) (lf 125353386082390)) (node (node (lf 6862972516324592599178) (lf 8412670170690432434248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106603593) (lf 5460866824533992112136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424567) (lf 882809992917844030) (lf 3424567) (lf 3424567)) (lf 13422362664))) (node (node (node (lf 13221601413) (lf 94565114265644) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651826838) (lf 9150621011627589025888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219142) (lf 828747003226963980) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506557)) (node (node (lf 14295474325) (lf 868438) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 1103492969312894996) (lf 13624713411) (lf 13624713411)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251)) (lf 1106010)) (node (node (lf 1335331) (lf 8486403096093294919738) (lf 1335331) (lf 1335331)) (node (lf 614469) (lf 1103478676869480486) (lf 614469) (lf 614469)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087)) (lf 1144037459983581280)) (node (node (lf 103915728511147) (lf 1144024264971337800) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101272265) (lf 6124994647185017716744) (lf 15101272265) (lf 15101272265)) (node (lf 3260743) (lf 7969885257028256448574) (lf 3260743) (lf 3260743)) (lf 1026930672914726952))) (node (node (node (lf 1155211) (lf 12214550582) (lf 1155211) (lf 1155211)) (node (lf 9224227824150620029098) (lf 1103464381204840456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2040037) (lf 7305649320498383061004) (lf 2040037) (lf 2040037)) (lf 954848892238331932)) (node (node (lf 14563844233) (lf 136354743648356) (lf 14563844233) (lf 14563844233)) (node (lf 117111478853827) (lf 1103503964563554326) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040053) (lf 882790193923620890) (lf 2040053) (lf 2040053)) (lf 100064886997046)) (node (node (lf 10773096719422698307588) (lf 9371972912422530613306) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075)) (lf 105563585773596)) (node (node (lf 12819243183) (lf 116555346788436) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (lf 3490135) (lf 123151745499176))) (node (node (node (lf 1187975) (lf 136351925076026) (lf 1187975) (lf 1187975)) (node (lf 4228341815) (lf 1103490769484300296) (lf 4228341815) (lf 4228341815)) (node (lf 7315693613) (lf 5682272796012252938260) (lf 7315693613) (lf 7315693613)) (lf 102263909990440)) (node (node (lf 102264984453258) (lf 864791189785149494) (lf 102264984453258) (lf 102264984453258)) (node (lf 927851487757353094) (lf 1130514567479771162) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712130743) (lf 747687700647411744) (lf 16712130743) (lf 16712130743)) (lf 109960223211592)) (node (node (lf 1035927981061849222) (lf 9371900858127027437632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307415701) (lf 134706147819630) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 8191237165519779430438) (lf 3227925) (lf 3227925)) (lf 1026906483659063324)) (node (node (lf 11879686289) (lf 126450683035734) (lf 11879686289) (lf 11879686289)) (node (lf 1585320401457315872) (lf 7305703361494888349704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079) (lf 126455380754476))))) (node (node (node (node (node (lf 548899) (lf 9150404810258172526636) (lf 548899) (lf 548899)) (node (lf 3691405347) (lf 1144037459110920278) (lf 3691405347) (lf 3691405347)) (node (lf 15101313240) (lf 972878683709308936) (lf 15101313240) (lf 15101313240)) (lf 3359083)) (node (node (lf 1433735) (lf 123158187999296) (lf 1433735) (lf 1433735)) (node (lf 140200686117047) (lf 1103503963624030216) (lf 140200686117047) (lf 140200686117047)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999)) (lf 123154362794024)) (node (node (lf 18143888187405) (lf 9150485880549023481910) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 134701314785312) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 792724797103849504) (lf 2039929) (lf 2039929)) (lf 1117002667811340360)) (node (node (lf 26940786663433) (lf 8412724209487914467392) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002017000365523092) (lf 1103490773510832196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309863) (lf 855785095679164458) (lf 3309863) (lf 3309863)) (lf 9150593952646429409308))) (node (node (node (lf 7158066364012550996100) (lf 9150485875051465343020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091751) (lf 1117018059967332442) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418382180388) (lf 7010429357724455305228) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3449251)) (node (node (lf 10403111059) (lf 14227816532) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421873) (lf 1103500665357533196) (lf 106115691421873) (lf 106115691421873)) (node (lf 974947) (lf 7969885233938512265236) (lf 974947) (lf 974947)) (lf 1144008872681259052)) (node (node (lf 516129) (lf 9372062982216054931510) (lf 516129) (lf 516129)) (node (lf 14564270277) (lf 1103478676735262756) (lf 14564270277) (lf 14564270277)) (node (lf 208915397509228) (lf 999906875724562464) (lf 208915397509228) (lf 208915397509228)) (lf 139647037456470)) (node (node (lf 1417261) (lf 109957203279944) (lf 1417261) (lf 1417261)) (node (lf 53332287332425) (lf 6272523563778688778248) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473723) (lf 909834889216999492) (lf 3473723) (lf 3473723)) (lf 15301640232))) (node (node (node (lf 1122439) (lf 9150593961442522431532) (lf 1122439) (lf 1122439)) (node (lf 16711688377) (lf 9371981942711529554020) (lf 16711688377) (lf 16711688377)) (node (lf 16040911047) (lf 738667307118886924) (lf 16040911047) (lf 16040911047)) (lf 3441023)) (node (node (lf 5838921751) (lf 15435874394) (lf 5838921751) (lf 5838921751)) (node (lf 15235342531) (lf 1103472078725873686) (lf 15235342531) (lf 15235342531)) (node (lf 2023603) (lf 891813891356016662) (lf 2023603) (lf 2023603)) (lf 15301959780)) (node (node (lf 11476967587) (lf 8486457139288823463994) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 1130507971215212582) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544365527102) (lf 828759099465662500) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 136348770959466)) (node (node (lf 130304007577741) (lf 9371954905720602493000) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033349713947) (lf 693629111553441800) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490125) (lf 8191327254005001420868) (lf 3490125) (lf 3490125)) (lf 1026937269984591912))) (node (node (node (lf 3020136461) (lf 136351656640566) (lf 3020136461) (lf 3020136461)) (node (lf 12953559227) (lf 1103472077786349576) (lf 12953559227) (lf 12953559227)) (node (lf 61030076801099) (lf 828755799320117260) (lf 61030076801099) (lf 61030076801099)) (lf 1026906486276390940)) (node (node (lf 118759605059732) (lf 16643981418) (lf 118759605059732) (lf 118759605059732)) (node (lf 954873085387358340) (lf 137999044313114) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121147495) (lf 6493992588950267789338) (lf 8121147495) (lf 8121147495)) (lf 1035930178205564986)) (node (node (lf 125355869642914) (lf 7822320312737077985344) (lf 125355869642914) (lf 125355869642914)) (node (lf 116562394103954) (lf 1103503966308384816) (lf 116562394103954) (lf 116562394103954)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795)) (lf 10469851164)) (node (node (lf 16040452263) (lf 116555346821204) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862863) (lf 828753600028393480) (lf 140202833862863) (lf 140202833862863)) (lf 3473755) (lf 1144039658134208552)))) (node (node (node (node (lf 1204357) (lf 8486340038001930223660) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1144039658134208598) (lf 12550824099) (lf 12550824099)) (node (lf 7181492323) (lf 8191237149027105013768) (lf 7181492323) (lf 7181492323)) (lf 3162479)) (node (node (lf 9731940489) (lf 136352327729216) (lf 9731940489) (lf 9731940489)) (node (lf 140200551833775) (lf 1103466580496564236) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114718415) (lf 738671705165398036) (lf 17114718415) (lf 17114718415)) (lf 136348770959400)) (node (node (lf 103914386186381) (lf 100061598629942) (lf 103914386186381) (lf 103914386186381)) (node (lf 5973286983) (lf 134702925594656) (lf 5973286983) (lf 5973286983)) (node (lf 206716307144792) (lf 972868784883023904) (lf 206716307144792) (lf 206716307144792)) (lf 116557561413716)) (node (node (lf 1400875) (lf 9371972915721065496640) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 1103500669249847366) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 909828291610361904) (lf 3244331) (lf 3244331)) (lf 9371972895929856196636))) (node (node (node (lf 4630585349) (lf 954857686116761644) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669463) (lf 136347495776346) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369543845) (lf 7231799293808627335180) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 14227947604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 137998641659924) (lf 106115624304824) (lf 106115624304824)) (node (lf 1007699) (lf 747680004065984534) (lf 1007699) (lf 1007699)) (lf 12483387450)) (node (node (lf 778267) (lf 8412580091001303466042) (lf 778267) (lf 778267)) (node (lf 972888033719779464) (lf 1130507971080994852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007277) (lf 6272640672762163413028) (lf 2007277) (lf 2007277)) (lf 136348770959450)) (node (node (lf 59926403964941) (lf 109958277021768) (lf 59926403964941) (lf 59926403964941)) (node (lf 12691792317210438565960) (lf 5682263782215928414216) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3408193) (lf 972886383511928902) (lf 3408193) (lf 3408193)) (lf 17046683688))) (node (node (node (lf 1122313) (lf 1116987273641803820) (lf 1122313) (lf 1122313)) (node (lf 32439015923739) (lf 1117019159479009382) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407143297191) (lf 855760899175350284) (lf 131407143297191) (lf 131407143297191)) (lf 85771235426332)) (node (node (lf 10134659209) (lf 125359358771296) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 1103486372377247766) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795)) (lf 16644104312)) (node (node (lf 12013854883) (lf 1144016568389910586) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 1103500667102363686) (lf 16040714439) (lf 16040714439)) (node (lf 140203773386943) (lf 891813892295540772) (lf 140203773386943) (lf 140203773386943)) (lf 1008892084880736284)) (node (node (lf 8707709976289488486564) (lf 1035937872572366920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765696388194831515674) (lf 765686706262507528) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375445) (lf 8191327255104513048646) (lf 3375445) (lf 3375445)) (lf 1144030862041055272))) (node (node (node (lf 95118293049477) (lf 116560715481146) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 1130496974085505032) (lf 12953559197) (lf 12953559197)) (node (lf 109412288167125515646877738) (lf 882806691430170636) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1116978478823964700)) (node (node (lf 1269787) (lf 7822257256844736544822) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404100) (lf 1130500273828397082) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523800663) (lf 828753601236353050) (lf 8523800663) (lf 8523800663)) (lf 105562176667712)) (node (node (lf 1368103) (lf 900825485704495168) (lf 1368103) (lf 1368103)) (node (lf 12544308436063486623764) (lf 134703463465030) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529)) (lf 9150422815860589019164)) (node (node (lf 1369129474381414440) (lf 9371954912317672259668) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 139653010940110) (lf 7969741112153366380552) (lf 139653010940110) (lf 139653010940110)) (lf 3514795) (lf 105564659515436)))) (node (node (node (node (lf 1335431) (lf 8412580083304722071596) (lf 1335431) (lf 1335431)) (node (lf 34638307680279) (lf 1144050653250650198) (lf 34638307680279) (lf 34638307680279)) (node (lf 15369789603) (lf 8191327221019652587528) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 1204243) (lf 13422510152) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656622) (lf 1103472078054785036) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1958125) (lf 855765297221861396) (lf 1958125) (lf 1958125)) (lf 819749699509993516)) (node (node (lf 846763051944411276) (lf 1116992771199811638) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899512329) (lf 134703730999328) (lf 4899512329) (lf 4899512329)) (node (lf 2056315) (lf 108863999754272) (lf 2056315) (lf 2056315)) (lf 9060434006)) (node (node (lf 1342130966965346338) (lf 954873077937373256) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 103367511432038939215151126) (lf 1103512764146368586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309873) (lf 7969885249331675054128) (lf 3309873) (lf 3309873)) (lf 954857684640038952))) (node (node (node (lf 13221568645) (lf 1116987273641639980) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 1026943867457142880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 56631493189671) (lf 6125012663782550487052) (lf 56631493189671) (lf 56631493189671)) (lf 3416479)) (node (node (lf 14295408787) (lf 15033172054) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 134702523645972) (lf 4765294659) (lf 4765294659)) (node (lf 111830139851395718072385586) (lf 6272631657866327261206) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228217940)) (node (node (lf 6509830173) (lf 900822185827434554) (lf 6509830173) (lf 6509830173)) (node (lf 13826089098) (lf 1103500666968145956) (lf 13826089098) (lf 13826089098)) (node (lf 1941693) (lf 8191102056431446442020) (lf 1941693) (lf 1941693)) (lf 123154631311456)) (node (node (lf 11068532857727317475340) (lf 1026930672914874440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101272277) (lf 5682272789415183171592) (lf 15101272277) (lf 15101272277)) (node (lf 3162439) (lf 999917876880851032) (lf 3162439) (lf 3162439)) (lf 1116998268757737512))) (node (node (node (lf 1188989886728839172) (lf 109963377180726) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015911276699) (lf 137999716098084) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040039) (lf 972854491231813644) (lf 2040039) (lf 2040039)) (lf 819740903416971292)) (node (node (lf 14563860617) (lf 139653010145376) (lf 14563860617) (lf 14563860617)) (node (lf 6778593349) (lf 1130512368188047382) (lf 6778593349) (lf 6778593349)) (node (lf 991349) (lf 765696601867157530) (lf 991349) (lf 991349)) (lf 900819990092513334)) (node (node (lf 8338730055520019054755) (lf 9150593969139103825978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 22549364808) (lf 134702523826218) (lf 22549364808) (lf 22549364808)) (node (lf 1148555359906676926) (lf 7969876235535350530084) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 774704904928591900)) (node (node (lf 8707709976289488437388) (lf 9372062992111659581512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123160135106716) (lf 891787497707929608) (lf 123160135106716) (lf 123160135106716)) (lf 3490133) (lf 7114244136))) (node (node (node (lf 774704907479523466) (lf 125356808634426) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35738356244535) (lf 138001058430984) (lf 35738356244535) (lf 35738356244535)) (node (lf 893035) (lf 7305793435686459179020) (lf 893035) (lf 893035)) (lf 1138728)) (node (node (lf 85772310036618) (lf 837769593363054646) (lf 85772310036618) (lf 85772310036618)) (node (lf 1468220762355195970) (lf 1130507970409906202) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7986667575) (lf 7969759136447480545306) (lf 7986667575) (lf 7986667575)) (lf 1144019867529101376)) (node (node (lf 1324114369164148775) (lf 8265096213702441074752) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 117112149942421) (lf 134704671424600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 7969849215037097885734) (lf 3326217) (lf 3326217)) (lf 9150539909450900865052)) (node (node (lf 12953460911) (lf 1117009263874359380) (lf 12953460911) (lf 12953460911)) (node (lf 53332690018337) (lf 7010528434717234380808) (lf 53332690018337) (lf 53332690018337)) (lf 3457381) (lf 11543461932)))) (node (node (node (node (lf 1597579) (lf 900814489246040108) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 1117015860944044122) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13134604257418382426180) (lf 6051198665889813790732) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619)) (node (node (lf 10134659219) (lf 13422641224) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 1130507969470382092) (lf 175926223028272) (lf 175926223028272)) (node (lf 15973843120) (lf 7305649324896429572116) (lf 15973843120) (lf 15973843120)) (lf 1008900883859898412)) (node (node (lf 8117414155484147122316) (lf 1026920777712959542) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 119310502125765) (lf 138003608223776) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007675) (lf 999903577189629984) (lf 1007675) (lf 1007675)) (lf 126453166162006)) (node (node (lf 783720904639398026) (lf 8486457146985404858440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882133) (lf 5534653800828964536328) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522871) (lf 972881985465417790) (lf 3522871) (lf 3522871)) (lf 14227767336))) (node (node (node (lf 11074183301) (lf 1116987273641672748) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 9371981940512506298464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400242012121219110) (lf 7010456379322219577356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539325)) (node (node (lf 14295408773) (lf 16643981398) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1103500665894404116) (lf 14161584323) (lf 14161584323)) (node (lf 2007219) (lf 7969741119849947774998) (lf 2007219) (lf 2007219)) (lf 1138778)) (node (node (lf 2617548835) (lf 900822187169611834) (lf 2617548835) (lf 2617548835)) (node (lf 614413) (lf 101166210785318) (lf 614413) (lf 614413)) (node (lf 69826438225983) (lf 7305676355290286866468) (lf 69826438225983) (lf 69826438225983)) (lf 1035953267949748324)) (node (node (lf 97318390292621) (lf 8412724213885960978504) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711950553) (lf 6272568599774962565128) (lf 16711950553) (lf 16711950553)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511)) (lf 1117002666804314152))) (node (node (node (lf 1269899) (lf 123157516910646) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 1130485978969063432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876169) (lf 7453223273088327909388) (lf 1876169) (lf 1876169)) (lf 85770967367708)) (node (node (lf 14564139157) (lf 139653278580836) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182403) (lf 1130525562327777302) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007269) (lf 891797393312579610) (lf 2007269) (lf 2007269)) (lf 1026920779927552054)) (node (node (lf 88255274378863047984037892) (lf 1035930175990972474) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107619411) (lf 1130525563669954602) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139)) (lf 109961632350236)) (node (node (lf 11745452199) (lf 1117009263874195540) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701911) (lf 828752500516749320) (lf 69825498701911) (lf 69825498701911)) (lf 3277145) (lf 7114276904))) (node (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (node (lf 69823216705591) (lf 1130512367248523272) (lf 69823216705591) (lf 69823216705591)) (node (lf 892973) (lf 6051225691885624573972) (lf 892973) (lf 892973)) (lf 109960223064104)) (node (node (lf 1286173) (lf 8412580088802280210486) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 1103500666297057306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114783975) (lf 765702099425329184) (lf 17114783975) (lf 17114783975)) (lf 1008916276754251848)) (node (node (lf 1035927981531652230) (lf 105559156768832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 1130512370872401982) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162391) (lf 7969885243834116915238) (lf 3162391) (lf 3162391)) (lf 1035913683048022044)) (node (node (lf 12953460881) (lf 7114276950) (lf 12953460881) (lf 12953460881)) (node (lf 123710025212121) (lf 7969786148149640167432) (lf 123710025212121) (lf 123710025212121)) (lf 3408231) (lf 11543593004))))))
set_option maxRecDepth 524288 in
private def p24518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16540f94ea983f639b230bc6370c2e12da74fc3f306ad3a760c2802d00a13a560fd82b09cef0fe41ab4e3b834e0802597c5210a46077414c4b2980c239da592c14703a52abe02e8523037e068252bc03b0382051c0b2462580c23ae22c4c0910401062e03480530ae215e20b7c35f07b60f2a07ccaf301f23a540278aaf1cce13342608eab02de08fc74e81e91d0d05be3d58e9515e61894754804f155e0904761850d111a18a430985891cce05bc113818b14ae2b140988b1094af0a740928ad08a1b135c75640f98c4a295c5798e6701f23aa402f8e950f56013c29684cd098214a47618aaf09ca2c9411f816f1d7207540e78e9f03d603941cc850d1d6218a2592c52d0a523a740f081dd039d03e63128af31d2a1eac0278eaf155e090407c82271d3a2c940ee8187165103e673384cd098208fc5978e3b01f22ca40f6888c81f3017c296852b0a46076c100809101f23b2e72c80a102413abe5798eaf02ca008472c4ec983da0a8a757c05f0a5a14ac291800f007e00ec75746259d523b0c26b87ab03122bcc74a804f0a463ab431286270b622abc120887b111a3b1e13c829e9d8b14b4294852303ae07540ec81a49d872bcc74a804f155e09144734eb98a463ae2557ce67155e038a2d1c6370b453b060fd81649d7f148429181dd05293af604881c304012bce5798e9515ce049c560822915ed3aee75385b09d7305340ef81a49d6f076c0bc4eb58a163ace29386230c6e18d2758c6130b12062a757c12101f53a564328eaf1d2a148413f88e88acf159c2eb4eaf8a4621ea74ac52310f63a544324ead89ca142a755c05f0a4603f407c852d0a56008400780a102ca070c09045e38c6e178a74acea90a2e3aac71c8e950c893aae46483e311793a5631b85a31d293aa629088e89d4f189c3124ad195ee399c5684ea584820aba751ce6715e53a862ee85ef0c95174631b85d09c771484291881110a209e440d45a1853e38ec2d0454589de0f7c2a24e9f80be148c050810b01f53a56102827f04a5399632186411c912bf6576846915f90a4e74a829303d614b4290852303d239926fbcdf714c12abe0508e58955b112424a4a8b955e2ab4545810115212ab6083810315592abe5578ae7020a2a52149ce9505263a7a74ec5210a463a7274fc48704ea200426b85170a42379440142938a42148c123824505253a7614c824105293a560f58e8696332c640928ad895833a54560812315893a6e5848123024a2bb47338aca8b1b18bc2c645718c3e15c2748c1871d213a6632185a09d2f018c19b407580ba01d274ac12502562b9a748c02b00a137be5758afd0876384457d45bf896e149c6f786148b0f163407981968ad715ac2a2458589ae15ac7244563869a3a422aec0cf0235000e2c285870aba158c2b685bf00060152749c14302e93a4629083f09d1f07840d24e6780be399a2cbc5630b2d3a367458b0102662b02745c12b025e2b7a001c00305f115fe317857e9d1314b429185211cc93a1e294849e9d0b148c29082a9044e0a4a741c215053607ba740c05d00e539be737858483df07bc2ca81729cff18bc2c24e7d84820ad273dc52d0a52148c0e981d700c2078473b4e7983ae39de0a381a48b6f18bc2db4e758a4639ce02f80f89ce30aa414a4e6f8c5e15b22bdc6310af539b62918b2180c22c82700c0631c0139ae32286098c6e1822733c5231ccd2c860f081a082db39ac590416782ce00440b64e6b8a46048c0928b0315c6017c7334e69828605ca733c0a701f9399615a82949cc713942a18de39bc63752730c04d05760c0272fc013004a059272ec4ed1cb7150c2b5c6410ad618ce31985269cb3148c72bc05f01f939561a683f09bcb13946f24e538a4614840f482948b3f12342a945698ad2167a0a7c14f02a2135265fc171197d394627c8e4f8776393626e82470a29159e2b3862a9c97139c6ea4e4989ca38d22f5c5eb0acb15943128dd49c8f18942b285b1053d391627982f30729390e27e8e4189ba091428a4e3f89fa137412185149c7b052c0134e3b8ad616b271cc4f10a89166632185989c6f02f408d4e358a321512719c1710439186630c84b68ba7189c2e94e318a4213e42a94e2f8552127c29a8513081138b62e785e18c861782715c5e10c861882714c3950b9e176632185d89c4f148c12f8261041e067a712ce2109a9388e0ff81f70119125e24b853a9c430084011841a9c3f05540f1819e9c3b09bc29d4e1b83be067a70cc4db073a0d6c1b64e17801e008c17341498292051c7064e1584be3834030814703c2067a709c28504bd3846031834705860cea707c1f10b2b1614317859484c7148c13482629c1b148c1314e0b81020fa2704c34d07d1381e290826d0a750bf602682fc884f13642138e058a4e17d43138638829705240a584d49c0701341a382fc9c030d2419d4dff86a20232052c0a506cd37f626e84f90a2937ee023809300b537e6023832b00b537de54183c5151137d6293829f0c6a18dc2d74df38a3a0ccc23b83c91be3149c2f08def8c8618ca6f6c1e3034137ae26b850b084237a631185f38c6e17ca6f3c51d06660f3a6f2c50b0a86378e3108de18c861902056c0ad01ed377e26b84eb0a1937761b18365004d376e28f820504ee09420c0c14d03be06026ecc51d07b60d7c1e44dd782e2062a6eac4d70a11) (q (ReplayFast.packedGroup 6 0x12c0bc433980c60ce20bec04b02f905ee025817a82ff012c0bf41a580c206920cec0610339067e030819e834301840d041a380c2068a2acc5210ab1155e29085568aa714842a9425f8a46097a2a8c5210aa115562908554870713841c142ff809a0bfa066c049019901c602e807080ef017403b443189be10c21c4c4e107110e162708384870313841c0438789c20e1a02dc04700b5145626e851484cb148c13242618a46098212ec52304b902b602f80ac81ef017c07b40fb80be03ea180c04d06010c0e026830280e70cc40394a5f8586380a4afc0351bf506060258180906703cc544477f81e62a0a3abc0f314fd19060798a7a8b2b03cc539459181e629ba2c3c0f314d1158e0798a648a5b03cc52f451781e62982260c41505990c163098590823309b40e74117823214e408b416d885e0ba207cc04d060901ce28484cd098201cc7338a9080e701cc07c40fd87be20ca07ccb2f0a1101ce28481dd0a42148c14a8ea90c82148c28481dd0a421304266858704760a5413a807301fa03e41ec852d0a56047428b8521019e2a2c3c981fb0eae11fc2c2879101ae38fa07ccaf30a5a14ac08e80cf151603e43c040738982133411d809300ba00c4296852b00e503f6260852d0a56132408e85950ac6126c228816d01fa11a459d8b0915362d6c081843b06661dfa2caceaf0b2919062e185878a12077429085231ce1142628480ef0b0e04c42848e67024e2b12312c02305d9170e0798a768abb118c12445098aba14222dcc14503ce012c2e1455d825a048c58840af819602ba294c08107e11426573812715ed0f1e0308dec8677078c24a4335808e00d402d42f1878e16fa14dc0610a5a14a42918e79034108ce06a823e83df0ef4204417786be37ca09ac353011903f657e8af280e7157403940f9878a2dea079c5210a4604d407981e5053208cc07c80fd15822a541a4850881fb0bc407cc13501e6148429181e50532089c14a852d056a03f409a80f30a42148c0f282990466189428480f9152a0d440b640fd826a03cc290852303ca0a6411986251d1a19042dc40f38a4605dc03180f301fa008c19d8349152903ce0bb806312be04d407985210a462bac577833515da078414a8299034a0a6c10a802503de0cea19ac95f01e62bbc575818702ee384457d8331066a05b46f78e930622000a19ac1350a420cd20bbc1350a4605dc02f80fd00423a3c0bb8e67153e05b407cc0f301f23a6c2348b18953f14847618a959cce2a540928133163d2a56562812915bd05de4af813501e614842918aeb15de061c0bb80611cda07840d281a7052a0a6409e8e8282ef03cc09a85210a4616e40bb8aec95233afc59782a90475257e09a80f3099a1304290852303ba0a5414c82a91d4608ea320c351155904d607981350b0f2b440928b1085e30cdc743413585e203cc29085871cce04c409a8e5515ad161e0798afb0ac604d20f8c1a703e10bc6320895f05e2161a4afc0f3024e2b9a320c58701e60d4409a45c3889205ea2c3c52107e2161a284c52d0a56148c28445b981e62c0a2cac33f15210bc6291808b010a03f401081a51cce03cc07c82f1069204c45718ad908d22b2a178c2f10a46021407e802306720d4a2c3c0f30269142602f8e7501fa0054050808d0122048221cc5b70ad904d6098813515be399c58041ef830e07ba19ac52302ef07a414c8215052a0a6c75640f3866a14a424f80f30a42148c21c81e9053205dc55682270b7105de19a817706a20d3c0978b92887314842e183510b0d03ce19a8529093e10e418880f30a2e1484243850904ea07a424a845908a6115c4de89b7137613646f24509887214842e14439866a14a424f85090116148429183510b0e10e47454509866a14a424f808b066a14842918351025e161c5a98b69052a0a640c3829b042a07bc2ca8b5e83df022c0428523034a068409e81a703dd0cd619a81db025a14222e1c3f10b0d16e61a78b70866b0cd429081dd0a460a54154812316190cd60968b470b0e14841f880f3069a0d441a48b7f02da2e0421d82b91cd20cd42dc86310b85172603081d9011916ee0fe808c866b0cd45ac833f155e2a7a2c3c12d025e2e120bbc5210a4607a414a8299092a0a6c10a8433088e2d8c5a5818702ed03ce757852101e60fc2284c0ef0a42148c0918ac1162210e61198298832f018c19d40f39d5e14a41a8849f0a42022c291812d1d5e0d3475c8eaf06a214a424f812d1d5e0d245ae80f317023a145ba40f381e62d740968eaf06a205b454a8311011602241ec85210a460ae42348965127e3ac44af843908be118c4ad817b12c6136409e8e49032e161c320858f0c5e190c30f85c90c4216ec1ab850907460bda758c5230622116449f4b5d825a3abc54a83490116148429180f316ba2e0414a82a916e92d76757835109820d342648451025a05b404585210a4611a44af843b1d612a5675783510a52127c0968eaf0692022c0428b5d067e2a545578e9a952b048c54a4b5d8a42148c5ae8b81034207ec14a4aad8a42079c5564ec386a20fc2557c1d9155d3ae65bf829505522dc2758cb47052a0aa45a24eaf825e048c58f4ead830e1652734c2b906220be22cac5951cd10a4e0d48292866f018c1a58336960703e457ecafd16050cd623483349d5715c42e54b63888e2d8a0bbc1770b2b) (ReplayFast.packedGroup 6 0x32a40b4861f0dc21a343358efb02e2114c3a14a8f8d86064477146c7830a060c5fa42ab9dfa091c36886c3034e3b9c006801d02ca0aac3638061151e120433b8cff024a32da62ccf011556195a363c1910d990aae02e806100be0aac62c86c719ce30ee02e805f035a06a461d46c78d8e195262cc2ab0caa069c006801d02ca32a4363c0f10d7d19de33b815b0d8d312e2068420984701846418c23020604146494c23990601740308c230202312a555c05d00c231640818cfe951f14ec77686550d7e017402f80f1151e2aac0838ae49dcf020c29082990a113b8e771866a8d8709bc02e805f1dd2045c05880bd0d6f147c26b86c30d6e1afc23f8ee69e0334f465b82191a5d3bfe19983c899e70ccc2374ce7987206c46794ca980ba018402f8c3519ca06ac6734c7d801a00740b24c2d9df6086463e8ca9020e30b277ec01b01993bee02e805f19aa32040838c369df32d1c0ea4ef78906074a2d3c6070b4d335e30e85f7083d320e02e806100be30e466b810719053bd6399827f0db93bce0ea8ef1801a00740b54b7196e211b2771c0f10e55313e28f8e98987f017402f8c4f187d325e1ee8df2843f13ac10f4c4f9dc6325c0828c4e99b7168c2cd4c3f987e336a10fc21f1baa15a43164eef88f21b82776c01b001a13840604eeb87ba0f2a774c05d00be0f4c08e4ee787520d746f7cdef0c35398e731836c990f14e415a4c3f990e041c61f4ee38202040c6134c57820a315a0efc1df029a05ea3e3c1db1dc51ee63e382d70f71397628c84790912397274cc479032218cc74c82509dcb054c0aa84d49dc705140bd4d279dc60fd41fd8d269dc7371c1fc8d249dc302440df80749dbf096407d4edd89da150a76dc3171b513b661a783029daf07640cf4ed583b206ec0a3819c9ccb39943104ed39bd2142a768c40d0849088e7598dde8437086c25582229d9f01840f0808c9d9b07940bc4ec38156395a75dc1ab0286064a75cc043085e05aa20cc4191d6f140c26a4eb1814e0332161c34705853abe2368ead84ea063c12e4ea9894e1502751c09100e93a6e141820904b93a4e13a82ae9d1f05c46b44e8d88161082745c35b07360dba744c5cd0be13a1e1ad839b0a8a0dbc2e986469d0b0f4429d4e8387a20e022c0c1e1052d0b0e16182fe821316040844e798bea182a73ac4810a7539c626e82ef84e2120c29d42e585ca004c1774e6d899214ea734c03d057a0b9a731c5d70c7139562e885f3083e12c41b64e3985c20e2270fc2d50ba60db270dc61d1c2b181c2374e138bca3a9c2854e03873210026ffc27504bd37ee1ee83cc9bf3175c6fbc62b1ba937be2e9836e9bdb13946ea4de583c20a52691c6231ba916ee0fa85ba98ab09a429d4b93892202325c2cebb05412e061db840096ff0e645bdc0bd07052dd61cf8b5e96e3181c30e4b6981be046a5b1c1fb093d2d7e7598dd496bb05bc2b2c5650bc92d6e206846e96b30d741e74b53801e059218fc2bb063e0bf25a5c43f0c06185221cc03d1d01015617c843900a92d1e26f816a967700bc18682f90872014a597cc550686348a58fc3bd080d2c660498b11806e37e2586c03d00e92c2601680549607071429d4b0187aa14ea57ec5010aa10b1e16382c509a92bee11e82e695ef123c2a84af3827e3a74577ce6f02e52bb6155853a95d70c6c0298ae78aee16ac1ab4ae3893a14ea56fc03900e92b4614a829704d62b4256cc0391d012b16048803b15892b5e14b8ad184123832565c27109060752562c1c300e92b0615b82f6955f027c0664aad869a03e254fc1e91bfd2a6e1a68302952b0d3417e4a918b8a0d120e5c44701f107260e581c90a752a2e74c863295130aec17e4a8385760b9a53fc02505d129ee26e853a94ef005c0b245bf849e16fa321c03b1d0107460188e80839b074429b81cc8c7f3814212463d885e0baa31dc5dd096d18de2f083c88c6b01a42bc857100a118c615d82ea858300e403c42bf8a4e16cc150423d85820afc26a4237846e131c11e456b8a3215aa2c2c5190b0918be28c8de48c4f148c70a40f381e637da30fc03f02c9186628c8e628c27146471c461180fe3a22307c5231c2511c628d847088df146c237446d8a3611b2235c51b08d50f3628e83cc879314741e4442389b2108a212c4d908490dc626d837086df136c1b7450b89ae142a2a0c5190a81094628f8250879f14741e743cb8a3a0f2a129c51f04a5143e26b850e86db136c1b645438a32150a2a3c5190a8d107e26c841e88431364210460d8c4e1862300c6270c01176e31385da8b3b189c2ce45f58c4e17d22f7c6370c69002630f80088afb187c2be455b8c5e156a2dac62f0c1d16ce2da85b28b5316d42d445938b6a164a2c5c5b50b1516062da85808bdb17bc2f645e98bde17a22eec5ef0bb9175e2f785d68b8f17bc2e346078c261832301c6130c05171630985c48b83184c2e045f78c2617da2b0c6430ac117f632186068b9b190c2fe45ab8b5617322efc6110bbd157e318855e8b0718c42c145278c7e149a31cc63d0a4d18d631a85268c3b18ec293461b8c72149a25bc61d096d185630d84b68ac3185425b40098ac200222afc55f0011156e2ad800894e7078414281a494df0f5471b4a6980963ada0b7c51d02dd151628c85448b3f14842cf4a6580c2387a530c0611c3501e602e807882f3))) (q (ReplayFast.packedGroup 6 0x13402387010df6091438986830cf2031c231868b1825031e341804d0092118c33f8311018e3332390c35b06d91c4e026804b0016005c38d8713062235fc22e818502d63562389c04b008e2fbc22b87128e37118c35947018daa013402580470016005c60b8d831b9e0c4438081850d86357236ac71b1c86118c390804d008e0064005845d0daa0c3c18d831505d2302a399c45d05d50ade15b8b3a8e43118c390472b809a012c0238bed0e5334cc0c48d648e431c84026804b0dfe0fec686804b00921be41c78cae8e4301340258047061e0c6c5f6471b8d0e1c041d086828e271aa40b886c88e1f060c0c28bfe8e0709d411f468b88ae19fc179868a8dab1b5c22b86d48e03118c33f46fb8112145427c83ee8dcf09ec309829f0c9b16cc32646e58a761b861ea82e68dbf0a1413382b08dbb012c024828b041208fa36dc187030a351a36ac1710e091b1e005801702d51b0e22e816a8d6f14cc77c4003800605d2357c26904bd0bde15b830b05ed1aae09f81748d4f0af40cb46a38a02154a350c14f02f11a7e047805a8d372e1428746998c3a181c23546978c0e179a34ac2671d351a36024804701c91a2631185f3083d1a1629182670a751a0624684ff0aa1197623d865c8cfb0b6433bc40d083d19c61e984048cd7140414385548cbb0b5c20f465988d639ac2a046578a6e14d408e8adf023518962e385f88b530f741e4459d801e18920dcc47d02b607b40dc427d84f60a820b4c5a5010904261dd8514810b042404286990daa3bf4041800d003a05e433e827d02e21b9c22986e502d2056c65c805f025633a213ec69900c601740068061003a357c6328d6f035a34c40b4842f049b0cf46b5411f8bb20e5a042c1090d5609f408f824d077e14543518085010613ec27c86a1092a0a64353848904fe368a126c1090b3a020c030824d0cd606441df851509f20a64338827f1b0d0936084808500be093407883bf0a2a13e41f88cf90b52064439083e30e9116a6030805f19e909360848efd049a16a40c8872a849b09341da8dfd1de9093613a86590b3a007c00d8367049916a604180611b0e0a6427c81ae823f09f42ce811f02121a9433780670b5206443a345a980ba0184633427d823e042403180610b521a94397827d0e8d167e27f859e8b5316a438d846306aa1bea32ac1711695194619f833d185d16a62d4826f0212021432884f907d2154424d82b48ca309bc084808305320aba2d4c6ab02120214041805f07d216a427c82990ca233e46d0827f1dea03c433846518ca21ca41ef87328ca30f6c1f1873c849b006c00682af0566093429c80c1077603ac58c83808b53042428a83bb021202141f4805f0b52197438986570e1d16a6084865108c614541cc835b0b52195232cc083003a05e2328c08507d2017c34f86510d36195e07883db19f1195638084db0a3e11fc16a8e628b53017400f800d003a0b9c1aa865900ce117438181690d020b6c0ad8c5a835f0efc28a411f82121a5408f8655035e16a432b466389d22dd22d4c6dd01e2017402f8067187906be77e81090d2a047c32a86630d7e135c041805d00c2007402f80f1040a147c67a8c3d195606bc29385a904a608640bc8cee8cc7198c084806300c209f433544b7896e19862eb836c8cab167403180610e521cdc13ec1910666362a08fc69500ba017c13e86550cc209bc08f46618d2a09f433184d70a3e19dc31985e10cd619841998dd88cef11e4335465587e619dc32a467b85b60db233bc05d00be045c05886b684fb1a5426b851f04fa3bbc31985e10dba03c40b786da84fb09f434a466987d2155a13ec4eb09ae147c23f85ef0c4637541d18721040a09f4627461f992a32140818c248213091c36881090c3e169434b84eb0a3e135c75a84770d45199e02e800d00c200740b581d4849b308c61f824d0d19193e02e806103a607342428ef08c3f042434c85a584da017403081fb1ded042608486ae823f0f5405e811e8b3b09bc77442ab991e040c60f4109848e1b4477e805d00c2017c361810905561674327868501e2019c61c459d803a069c00681650b4a020c00e817900f600340308d2f0c3e34e40c3859d17b5187e02f806119ca020c00e8179055231622d2c083003a05e4031805d00c2169430f86671ac20cfc631466780ba01840c286c7177e2e9c1548bf7179e086408186568c3f036c61186548b4b01ec006806100be33b40c28bc90b3b117c02d42ab82120aac12386d10d8600740d3800d02d216742d2861f0ccd16960d3801d001a05a42d2864f0c3f19dc030805f155633922d2c47d00c2018c29a805f02b633946a08d451dc6119c21085fb0b2606d40f5849e8b3b069c00e800d02d2042477e82470da21b0c26b808300c2121c30f867b0b3a18bc14c874102b634f22cec1a7003a00340b4808302f2018402f859d02b633946978aab0cae12340b886688b3b1b7c275820504a216942ce821d02e2123439f467b834e0074006816904ea19dc041801d02f2018402f8c5919c9187e0d3801d001a05a404181790a3e018433d8689040a11f430f825104ea19dc780461f89ae2a2a084cefd048e1b443618083003a05e40c8861f0552147c26b86e10cd63b8c34680b108fe019c08485268d1b017402f8c2d187d187e0c882470da21b0c041801d02f2069c0068a8f1876) (q (ReplayFast.packedGroup 6 0x3762386c2870d451bee0ad847d1d191b860ed817e8d8f0084007816a8d1305140be468789a608ea001caaf01d9000600080028ccb0d442a783ec8c7b00fc060463585b63b42059c0b318ae33822c8c4f309d213bc529458f8a060c022bece0d0376189a2bdc0290c6915e618d83fb06ad074604781d0832713940c9414d829a2982186c729030e308a177c29515fa0a42168c34907d9087e3a6875302b61d920f8c3d305dd072626184bb0992133c0a781db02f501c601e8070838f11ec20f416d89ce102c344850a821f043c38883a30e19043e1d4839f0e3101f621d8174800b01f40028311008e05b40248a5d021e07c42968005060e071c5d7835515c62f04023804900962ef4183801900160ba42178bbb03061a1a087c16d000a043c167830d177d043e0f88049008e05b4002831117722f0c023816d00921bec2c883550d8e2eec10f8bc103922e7c0878069176e09c4080866483930d542c8810703622aac0e4421f8a7214cc29b8049008e14b45818c1f173e09c4083866483e30c1c002816d151e071e1888bbe838b0d741b641438c460d740a141939bc615020b6c07d02da0c1c00c800b1516064a0cece470a1d064e002816d060e006400583550e320bcc39a845305d105ce0b2843082db05b40928bce82db0c4400241438ba20db207dc6b905e61b22059c1070202311203ec59101621a32004c2d9073a370a002cbd50b22013402580051a2e34340b98d15001201a40e381c31a0a061403e800b1d02013458a80470eae2c0c1e983550d0d01a603e800b00e900260268049196202640258d0d00560c1c00c800b18a6002407d857900d2069c53b8d051d3a04fc2b7855f0af60b440598d2106d20b9a07dc009009a012465880990096343401583070ae215f474e80b31a0a0da431e83171a41002602680491962026401580ff0e7a00240988d1a8013005407d824b010e01f402682a91dbe344471d804b009a34340a183070032002c0c9858f0ae2002474e8d0505a205b469041738b22013402480051962012c6868bd5002a3a442b6858d0262346c0b980ff033a314c39e8edf01f634441258eba833b16445ea8005009a05cc07f804b1a1a3a442ba8597030e01f400581f100e105ce0268049196202640258d0d1d2215bc2bd802b060e02cc1b48b3b05aa3482002c59117aa00ac183804d009601243bf819d024a049c6638cbd198a0c5c18d83551d22061c6648ccd0ada15bc2898e7f0af62cec1b480b3000a026c0b9821f076e1ce20cecbd5062e07140ce8307024a01340238757009200640058ad519921b8457141c58efe16440588049008e03940e4812903891dfe2c8810701fe013403e8049001604947408c30833b2f540ce853908121dfc183804d00920c5c5768125024632b2576c04d0032002c0878a8b18ed1dfe29c819d080a0f642048591016200540328107038a09ac395ce57022d177613c8b74838b0e641db83bf0cb6197c336835b09d20e542ee8df6833b1bec0ce8591016201340e281170e7a07261aa8664838b14e4299853717aa0134023875703920d54343872b15da071237dc5910d3b02c437d419d821e04942c8804d0092331c61883550339043e03e80150016043c3bf8070833b14dc043804d0092005c083866504d609c40ce869d198606ac0d685390a660134023875714ee307c6a441c5810e01f40e2472b974201343958c23830a352253bc00b14ed307e043807d15da08020e4c00b002e07240b24bff809203925fbc4cf070d2f56023804d00922f140928bd6979f01340238bc997aa0c245eb4bc7861230025dfc049008e0c245e140f387b2022402480470032005429681971cb20e4c0798716976b14e42024b03810e01f45768b0304012ece00a8e57176309ac07b4baf8032002c1bc82e6975b0bcc6bf4ba389d237525c2c2d50acf159c1b64adf87b2100a3a4c3110d170c5c5c34591970a0c443458adf0b222e1418d804d060e0c5c3a48dc295e706145794ba183d6061c3954b858b222b7c3458307009a011c5c28c13062a1d246054b85808e0c1c18783090e9230325bace650a191d263a484088eff09a407d47498032002c1bf82e68b231a2c56f8b750e92037c1db8309008e30041838b3a85270a4c2c8407380e61dfa3a4cb750e921a2a36ec5010db92dd656f868b060e013406f83b716761a0a5a5c3111a412cee00c800b05cd2b7e1aa86c0955709c434e4749809a011c06f8c028d170d54183804d0096011c00c800b0e92328c5da868b15be0ba42178aab193d2b7e3a4804d008e2ed418d8ca70d160c1c5474aab830a1a1a3a4c3110e912a3e00c800b15170edc1734749808e2ec40238049024a2eb23a1c40d08ea10823a0c66d02761bd239fc40b083d18f600c800b0c791b1e21786c68e7b1cf466f810518a51cf6083810118851cde26f8e748e6713942a041c5838a080238dc0c101c51c063808bb1173a040c5d747018e022e8c0828bc68e03041c0808ba0818f031c36ac51300ab1c6c1dd8307009a011c00c800b00aa1c046014055860e011c00c800b06220c2436a40078d06300a000c00700020152389c26d03f60ad2380c311062e11741758da48df7012402380e28dab1ccc600468b809a1a2c188831719491a2e0268047176a0c245d9468386220c5c6d2467982d6121429d40c78daa) (ReplayFast.packedGroup 6 0x11dc28d84db1e4a320c78a87f89e4b325c4674841918a3c543fb47899d2e022c19c8025033e11dc28d84db00c60cc442086330bc23c945ac878901de09ac5688e269e4b293478a8852908328a478a88409e273c4c4014f2398763a5a78ec2751a7b080c12e45659e4609a4198856511ba232c46a835d155e3c722b2c2690aca233c461835d1a8a3c722b2c3a91a7a0ea42728565118934861cf8a068f13146c69087889e4709a419888df119a23ac46b835d07523c7623a82db06da17542fb85c50c0e18d41a28b5b02b201940c781d48cab3c7432a8f219bee0ce278fced11d2d3c7607f82691d2e0ce4045834b00460b2c15e8b6315ae19542188e5d837630ea32ac655066223a428c8e5c9df311ec2f74e5d89b6232446d835d08f60b6c30d86330c3a174c2f085c506e22d6408283449c77063c78e4b1d81de098240bc479102d291e58e8c77148d195632a80ff00c63a5c19c808b0696008c07b8e3b04ce2d8c7138df71cb938ee07f84db1d2e3b4419c80231d2e022c198826915ae063c71d8c7708ba114c47146558caa3be278ec0ef0406383232ac2670a3603fc7088e970672022c1a5802500460b2c5b1819f01ee11dc6fb86951c1a05e410184c708a2390c32a4ef99cca3be256bc0f715ad3c6e75d88c718c6234277cc4db06723c6c6fb8ef89e3703fc19c802308ee03dc1348339057a0b2c74b808b0a36136c198861b1d4e3c6c229843108be3c7414b82611556063c1d58c7711393c7613482090afa30ea78dc4db1df3231446f835d1be60f8c45c4ad795ae0982776c40d09b2141c77c861b0bea3bb277dcefb10013c660c78b5a9e2f00445344f158a363b8a789c51b1dc6237a788c40f11a13c3e23a84790ff535866ef8d609847103c2448c229e1b182475d49a9873e0eac4d44e6389b6398a785c8eb0912238a6a0cd4111213c2624488d09e0f13e42a84699890e1a62782c4f509b23ad276dcdf71db518961a2862508493c0e2fb86769e031544243846a9dfb139c2854efb8ff605b43fe4ef98a3611dc4568bb71dbd3bde01d80789deb146c777c4d71d692ebe23b851b09ae2eba776c65d08b2224a773c7651dc70b6c23b84db0c72186c58a85c70bea0d140d686349dbf18743038eba9db73b440cb4e9b88ea3a6a6fbc025002637da768c08b0102385275dc40f091211aa72ec27508ee136c72e8e9b85b63a4272ec8df11ba1fec72e845711b13a46206851b19ad399623b8e4385b6103428d84db19ad38ee58a8d0508ae2372716c26704120a0c12f4e2b88f611fc4244e1b83c6127a70ac2011875384e23f8b029bef0b2c15e81729bc710c422f82e68daf001436b4da382760afa6c5c2db038d361e46a8d6586aa22826b0ce4b10c5357e28d84db11aa235c272847716be35161cf88b69a8312244454d21875211dc6904d3d881a34e616d8d33838e37a46f64d2189b62bb268dc489198d33d629f829e82db0b6c0b64b3b967633d426d8d05163a238468ac2db08f605b2688c28b1a1b14042aa4d0591b6236463bc47718ed33fe16d8720985f1d9416d8c2e8833148c104841899f3146c23b85ee99eb237458e88e699db1ea43d787ab09123b7256bc0f715ad33a607783cc99cf229c455888110b222a445888af11660f7423a827b0b091bfe00286fe99cb09240714ce18a36103423a8ccd9c0a1082663c51b081a11d434c4cc5827634b24ffc3a313fd31562918c54930b13bc1f1856a9303188c2f189808bd717ac1fe4981930a37644c04cc38c1617d433b4cbd89ae136446e4cb9800a1c2a383c0050e0d1bb600286ec996f13a44194b5b88ea2d6a657c4f104f6150a656c2cf0ced30fe46e88eb187e2352654c28b195132ae2dd849e995314042ac4ca78bae17e22b2c56518c52ee65dc8646935f0e7c1d589ae994b0ea41d589c29947029c07b4c9f8a322eba64ac39f117930fe61f8c629927188c2874c8589622e82641cdf118c52f4e2898bd293b30f741ef89d898ef103c5d04c6787460eb44cb4c6386ba16a262dc35d0b5213947094c5989f22bda62bc35d16b238b41b64c2f881a30bc20f4c4398862bda629c27516e9313e72a86228cab136c3d388c511be2364430835d081e13b4244865493233b6c6034979931225e44ca898513222e645ac8e2b1c953116009816a988712e429d4c3f881a38542f34c3b8696127a001c00301d530c600b8087034930be73c846e985b39946ea4c2385e610f2238c40f091211c260fc60d0c1611ba5eac14708612f3e27488c097830b6470c4bbf810e009a5decdf906d92eee2eb862b1c952ee6753850c976f135c26d88b0975f17bc311850c9743146c70d4b9f800a1aca5ccc3a70752274a59dc8ab115e2c7626c8b1492b313e42aa495392a612244ac4a8b95160fd41fd8b1c962b146c23a840d1c352c0e28c8afd89ca2d7a576ceb30a1d2b8e46e847511cd21ee28f851b10f52abe1d4839b117d2aae6f68a8f9bbe21a2545cb1b07f22e6253bc24916ed29861d383a91141294e28c851b11d120ce1d18b5e8d6f14bc35b463588ea18d233ec4750cf9062e014818a8c5f135c317475788ea3b42308c27b0c25183e0488610888b099c30740f3808e01343ab80890a4203cc1f88832839311140e4469f80621a7a3bfc35103c6023239ac34d063d1ca605e83868e33082411c47118aca)))) (q (q (ReplayFast.packedGroup 6 0x262250cc35f1051275623b851b1d69270e1ee83e49313146c45888b3115611dc776497989062d8a3aace470a151c4623a8ed30ced16c61af89de8afb139c75a441982da22c42d884190afa291c455457d82da344442c8681115a11d428d8f04883316c40b68419115612043aa8792883310340b688b30b6222c45db88a706623a5c19c808b0592346c45684190afa0f8c4524419883214c422c840111260e6416b8d328b6305b445888a7066222a42d88681115a3bf431185e31bb222922d8c16d114e22a445983dd0b620cc423b845307ca22b22d8c16d1152229c45983dd116213945db851b066222ac23a856b162a339c31c8275031e08242f48ce904c915f6459888110b20a5c13d82491b410f9675d8e6b0c2505b619883e50d020cdc388816d09be12043c9826918aa3a5c19c834b15ee316461d802305960af42ab84c709c607ac22f843104ea06ec2be8a4301de16c44bc416d87ca270c0b6498188fa17ba0b6c3e50d020cdc3888e9715ee131c25c84e30696155c13a89811c56236c473816d11c1260674b833900460cc42418c55187626044ea8a42930307ac2d889951312260428545b1853e16bc2d885e31d4e142c5208a151bb228ba388c3e5066e1c444e18a19148f137c240879304d2315474b833907a62bdc61d802305960af426380f70afa10c2420c2d9108128a616c867d0cc319842fc4a198e220f9474b8339011600940118a19033e28a2521c53907a603dc7064a3186b62802514c4770a362bdc2638d110d020cc451485350a6e1004706839901de136c31c85ef0bd2188c5ac8d61119528a657b84c70a4628a413583d3188528a607b8bb51c1928661f28e970d020ce457b84b9098e1c440118331090631541e980f704c627560c78b3a8f27120476d47118e220f943c989c398b23a5a3c9c3e50f260cde14283370aad1e4e24083e51a223a5c19c8c3b00460b2c15e845f086209244af83c30f251c461f286811d2e0d2c57b8c590aae131c25c84e3050a1c423c9cd110f17033407547118672004c0128e970116146c26d833108ee1c440cf8efb0c7217a476885371c1a03bc5ac8f1511891c4623b8331090609a462a83d702d61c44206878b0c162d6c0c781d5022238323c5c5f505b6107a388c8cf11ba231445c83a90e21159e702867687cb0f9429a84050ace1e041f2856708ae12041988a288cab230c1aa88968acf0f9424083310ace1e2c46d456786620f9429b8483090219542b3479182f2114232ac51b0caa1e4477188008f23146c77187f91e561fda32acf2511b9159e1988f1287cb159c1f286550ce21d9a2b3c3e50ace1e0623188d30cf70d5444f45678ace2b4432a83e50ace1e4c3c0867b0ce21e4233dc4e506ba1d9c46d83d308020e646ea86230ba219ea3c0c6710f011e4e33887928f1f105c5ea456787ca0cc43c7845308be159c4e18a1d06aa26e23c7c3e506621e3c5128a4b1492316c51b49c386ba275452089c3194a2e1428649d586ba318c62d8b990bca387c4e945679462295452889d506ba32942b3478f86621e2e3c588c911ce316c469478b94622954521851d06ba0ea43bec47b0ea70b6c7314471874e0b641b643e587ca1954031833114323c845238f1f04ce19c474b833908ee022c1a580250046115c0cf80f71c4e383471784c70a2a0e642388c8306ba1d4a238c78f0efa11c43c54a478662115c514c4631c7511c61ae851b09b6103c24484ed1d7611c430586450c1a3c742a14a1987ca137432a84db066209a462a8e970672022c1a5802308ba2d8c22b8a1907a62b5c0c78b1518ee1e2a50cc26906623a5c19c808b0696008c5b1845708c628a4732851b09b611dc50c8a471dbe28d2523c35d09b6325a50cca1906aa26da514ca47145138ee23b8c2f1c0638ec2f882db0ced38ee2f085fd1e35380e4678d3986aa226a617c8d70acb0d5445143e58aca0f94568cf210eab137c1348c5507a63a5c19c808b069630ec01182cb057a2d8c56b81bb08611d4e3aa8f150ef90f961f285650caa0cc4338851b1dce1d4a1f2cad10aca195413483311d2e0ce423b808b0696008c5b18c2f07a610041cc83e511ba232c1ae8c8287cb0f9469c4c2f88ee2b5c0c78c2e87cb0d746f686230bc60f941e44d39918a1d8c20683d31c0634e2568c56508ee2b447218a4c95a311dc28d84db0bde188c2878399080d291e23b851b09b6291c31c818f0bd22b5c5ac80ef15a20982514ce651451372e23c863888e3103c1ae851b09b6178c304861716b238ec2384d5f81de063c7064613891213b42a045658c2615941988e9706720d2c15e845308be357c46588d51e1622841ee82d51b95357e6af83a918b637b4463862308ee3c32309c6130ac91e261ae8e628c27233447588d706ba0ea4229845f11ca228c2b3c2d50ace392a2b2c5650c261e2272ac6231a7b0b6c72a4c3f87c6280a309cf0304ce146c26d83311e1e3c9c46e88cb11aa30fc206835d18c60f740c785e50bd21a5432588670c2613c413a8d3d0c193cae1ae840d09ca146c26d8c6307ba17942f385e90c1a181c325820316b63ab47244f2789ca3c3c1988f25081a3c9c62d87f90f4a3ca60ad8dea9e4f230c1d48d389e4b231462d88ce9e073c3c46f88cd11d6235c1ae83a919070b6c420cf030baa0db23c4c5650caa0cc43c4884106ba) (q (ReplayFast.packedGroup 6 0x18d2548ca910bcd29962918a649b97146c6e54b5d89d22d72799c48707b23c1a798c08b03c619a2797c4d716053cb61a48e969e5717841e544b18666379c1e684b107b211ac2438f068b0338342c0825e9e4f008401283669e4b0a2c2ed4f2183da1b9a209c45d082520ce4578859114a146c4194f1d81020fba713c2851c4d3c5628c851b14a9386616a8e189e03146c2f74ed7960623326b0c3d91e0133a66218b02990b051c76b441388be104a4e1c3d919d1104e6b08413138635946b084131386266c6424df984462172642cf1f1da62edc1aa822310ad319e7598ddf10b1270e4cd889910be235445488c305aa13ac4e14b5986660d141fa81ad190a0f224e1cdf90389189e23f8477105d104e78f8d6113363b4c5db820904d6148c313879101de34441ec89c316b2232c759841296b33c7c7698df11e29270e44983551151189e6b0899b13863c745db8f1f1da6082429186390bde175c2f486230c4e104c46546279e3e09ac1ae8b590bca0dbc07782cf0162319c31384310a6a046a209c89705aa392c7318413118d3c7e23b847f0ffd2d667758b59066623a278ec8991186211478dc2d50bc9270e6b088a7115e0ccc22989c29e2b0d741e54f1386ba379a786c011004a0b9a50ec51d0a362872782c28b1a221a8c781c48f07d1104e1ac84129d6f12a4731441389be104c75b4c4388ee310a775c35d1dd5211623b847f10892ef625a84ab1779279e28e851b13cd37464f783ad1349319e26884171949259e4b38976948307b414f4967875a259a502c9c5148a29045028a3d05e612246e84a618a0209224f6c35b1cc5266e4cd8a6118ce3c0a4d4ce6504b9266e4cd89a91e09266e4ed89ed074a266a782c9c5073a2812781c9df0742268a77dc4e509d6139c4924173804a004c20a81729cbb0f5405e83bb14de0484586808f1cba03b41228eb09ddb23a41ee88c89dcf232c1d188b49dbf13e41428e151dbb38c41a883e886970d241a58f069db70f541cc86549da7147428d88c89da313ac75dc4e910b53ad675a88cd07b6230275ac3df07ba22d2757c8c31bce234a73ac4d715d939ae02f806104c1347e1fa83fb1a3d347668e83f91b7d39961078211004d3976090808f01c9389e130825f00c2131c7134e47850a0aba71dc26b14dd28be28e851b145d38be1ed8df29c4f0a14713826103c6154a70fc20905161404673823e94cb097453284d49c2b0a142aa4e038c6617846f34dff866616a2428c47708fe21425c2c3d5170937ee28e86330bc20f540b78df781de38da4d9c3a3075a26ca6ecc40f09123abc76e4da188ee11fc4274b1d831e2c726b0c3d504d6137c2918e74992f0f5405e83b90711316605e8120988711fc41e497f87be25fa61dc0ef1bcd20ce27588328b53146c31985e10c3a181c1ee8dfb0b5203bc25884a908de15ac0c78c42976b052c0b245db89fa082413585da970b0eec32a479184120a2c12f478984120a2c12e45e58a3a1e222edc25d029a1e42198c2bd06710b2e1ca85db0bc90b260b68bd505920b2c3c088e685970b2416588db08f6234c46484d706622e12165c2cb05920ce419b8e2b11a60cc446d84d911922e1628e8b8493ab1464272847b1ddd0b2e19c8e9702da2ed415e8483059610c457b8c3b098e06ec4ea4bb59d2e0d2c4bc8339057a120c1658431004639741348483011613842918b0115ad2e861ee856a970b18cc2f08dd91179195605e838887cb120c62a43b582c6058401342c982da0b241f283d1076a10021f2c2c91d2e115c231845d18b20cc47018475185e19541f28b8497330d7c1e443e587ba0f941aa889c970b22644688b99116d1e461228718859305b45ea82c902da0cc474b83390f221a0457b84c71196235447188bf08ee103c1ed835f1bb2179c303846f031e275465e8df293ab008c27084811bee098c62a83d501ed1e46164833111962354475847707ba0f944718453197a05dc45f46958122127a2c2c3e307ba2812164ce9705922bdc27184d713a90b2619c82bd059205b45d08bd51a363a5c0458339004a0d2c4bc819f0d2a262423b82670596008c7088063066203dc713879104ea2ed45c28a4311a2231c1ee8584976b237c52188d8974305b45ea8339057a0b240b68bb5192e346c206847504d20ce40118e970116135c1988ba09a0b0f744434c9786720af4164816d1a363a5c19c8023176a09a40458ad708ee0ce415e82cb1d2e0d2c28d83311a0a114c64b4d05831e135c1988d05090610c4699c1bb093d2ed619c82bd0592008c0128e97011605b40cf8bb51a370f543944bb58102022c5da4ce7829a09723c8cca5098e11443c8814d03ca0982652ce0d04be07840cf4c9789ae18cc2f088c5119e376445c4c6389ce13a45094ba195ae063c5d04c5b89ae2d7a621c27504c12f561e88b80976b2b5c29b8e14973313bc20684891d760bcc305860108792e1640184d719c2056c3d74b639bd2375259dc04105d1205e23a881695a30ee41c14a519c9203bc6ff4337890237da0b6c16d066e22ba523c1ed1be9290e2448ebb1cd63b7219bce97066e316422b816d066211dc45388b3115a22941f183e488331374291820909fa135219bc41913120cda3c7c78f033d270e45388b30fe622a44568479138526262408e9706720d2c5b18df6866f106419b816d0662) (ReplayFast.packedGroup 6 0xf3c258c8c90a3a1ffc26c847d18950f3e212826b18ae320c3fb4223915e10942098223079e20aa212c0fd04d60f4c70f8501051610942584223882620bc13588a713ce088a1e7c26b100a0ccc6ef86230bc618245ad818f1c1a0f3c61d422389b2088c6e5861b0c3a17a475386070666392c5ad890b031e1a044e18e0c8827104c34b4499850a0ac424c85528d2f2c54458466397ca061c69a461787a6171e1df84088a8313bc3c885408b630efc726428d851a12442a9442581b21022209c0fd07a610241df80fc879f0d7450c42f186ba16c20b7c6971bcd03f60b78413119e104c0b788db05e205bc2098425079e0bc40b7841304d6185c23c884d106a20e407e84e50746171a30bc3cf05e2135c28d816f082609ac2a389fb1bfe283a212c2090ff6109445c454789ae32da212c3a31bb10f3e78282f109ae146c0b7841310c23c3c11183a311710bc62098cc302df1094469816f09a60bc41ea8b7f02de10941e782090406217c27588c3081a146c26c8dd50c46185c1af88b6879f0f3c21288d485e30bc4212816f04121fe442f84eb0a8d10960b784d30cc60f545bf842502de1ffc23e83cf11ce082443284d91da6088a331c42505e2198c1d488ae8cc705bc21288af05e2198c10487ff08fa395455544679c460ad2212c467106609ac2128a030fed1096233883302de08241e7883f084a27aa233c663106611d428d816f041213641e7891f1606119a50dc51b1c05214e1ec8df282df05bc469816f0ff2214c50d84e50a8f151c3d24a1b82de234c0b784d90a3611d450d88b711860d7c71d80ef1be23aba50dc16f0cc6235a429c16f14351e4675083968b8f0d7c6ea83cb8c4618842f18de114a20f2a2a3c40d08ea3ca20b7c83302de0e8c3fa88bd02de214c2a38425881a11d428e84d91db60b3c6e5861b0b8e17a42fa8b590849151e419816f079e247a0b7c8530a3a20cc26c826b0a8e1ffc23e86390bd214741118865117a05bc57e80ef0f2223a22acc4e51859151e429883304d628e42a38a4d0f22156407785a90fe9293623a84d904d62c0c23a84d91bf623022acc3d5081a11d428e84d904d61e4414587891c3e140407784b1017a063c06c838306b215622a3c4751066136458185469473214c4f58832940f03bc2d44a0387aa1fd46fb85a893d713644f58e2f10b527ae23a851d09b2088a48fc3a3155e229208fc11f0c41214e429853d106613641e787f71dce11f476b485390a63c14466485390660f3c3fb883f9dce320a419c833079e13644738e2f117d20ce1e788ca8eaf11d450345a987462d721e6c757066617c42f083cc8a8f0bc4331826b11660ea44748c571199119e26b84750bde188c54742f190660f3c20986631e2a293451c89f309b62924425847904d6289c2d4854708ce0bc45064833879e23541e7884909b2198c78a826b1066214c427883f081a16a4178883690670f3c47383cf0cc62124419826b123e13646ff88ca923f176c519484988fa11d4427484384b208fa419c3cf1161198e67388331092104c4f58843146e11e428d84d70cc6280a424cce71066104c455891f1092146c26b88351c56198a48fcce7082620cc455826b1e76357c6f48f05123d37a61d484d71c56088a6afcf3b0752135c23c8d5f051614043c8878901de063c3318b5f094e12a42ac89fa9abf135c23c83a91abd376626b851b08f2357e111886099cf20cc2098cc3879e23722accdcb0c6617a42fe83cb0ab211b2641c47d09b23b4c6fc4b1d99863cf22acc3d9090e1562419c8331152286c26c88d3116e146c23a866294370f3c46a4833882638ac4198a1b1e0a2c72625c22310c92c7676886379da60ea431b4b159002232c2ed88e6943720cc1e788bf155e239c1ad8c828ea7146c23a875290670f3c458882f1e0a20ca417c47d08ea20ba419c4d91065281e6ea8de9189518de26c8b5e8acf18dc2f843cf879e159c20988ce879f159c1e788d28bb7146c58e44b18412339c38c43cf8ace0f3c76f88d7118622dc26c835f07c637ca1e7c56704d612c458a82090bb609d41e784750a3613643198de10bfa37645038985116d281e22b8a1a879f11d428d84d91442281c1af8633066617841e74b158ace136423a84b1110e235c461885f116e09ec4c243cf879e357c58a44b19dd603bc2b384750a36136431984b11185256676e89589dd738ec13584dd09f23cd41018f25081a146c2b3846309b2230c42f88b7115222641af84f7073a0b6425b4ee3893a0ad2754c39b19fd0bc631985e10bde1914277854502de0bc413a80ef0406097a58ec3331dc526f61aa89bc8a8f0f7426d85ef0a8e1914754454787ba17bc31986450bc217f42a38eeb08da09d458e40fd87ba03f24bfc3dd12fd206624488189e7b10342364f3b8a3a146c5124f1983c638c272ec171087d390e718835112b134e61a483e8995b1a5c23545678ace118c2098d388acf390c1358567115e39745c24567882638ac65682d70a3613642b34cad8826118c7218e2b0a36136430d85f5112632b45c24e4388c6104c69c8e2b1c8619ea62bc33305b6071462b85d501de181c78c8e0c90830e9c4204e2f86be38ba79cc8db05b61792715c4771c553cd62918ca51c1a008479a4f37858e03e279ac02506ce3b92670c4d919c112c62f085fd096118d628d84db1c0a))) (q (q (ReplayFast.packedGroup 6 0x1a7c49582f101d924ae0e181c10d3e042c49582630a1e08241248689180e26446c88d71030e1efa495c6211bc2070c0e0826b0216098c130820904ea09243448ced096f301c6c881871ae10bc612480e5041208a412e41438a46120426f826b106603f2039c14307a601cc1cc840880e701cc22982f1096d20ee41e8489107512de475885114a62edc57642f194a62edc495897b1b4212dc44782f10ad512de2c884b692f7177426b8e1292571a5c49542f192f609e417889e31cc51a5e27284d71e3e1a5a502c23911ef036411f473b84f2254a24ac1e9092915963c588d487db01d40b9c09113d5050e42682bb08a601cc0b98a510286120415d84530aca29420a1c1eb0122126c10081dd1336022c17f83ed07861cec502814307ba23da39dc50d127e18b437385b319ea370439d8dc88acb127c243899b0aca24fc30c83c30dce1cec692829d1b2929460398a4192ae294c4288a3d9cea23aa518c2790541254e4008a410f5905ce03982bb090205ca2e1cd2d1b7e0a746cd4143918609e46df40738576120426f827100e60f4c41984c90862070c4a9849e80e7050c21585c302860ce420b806d04e2114c34f805d0902137c51881cf03ea126c039811507860c041f5835317fe0232518c1bf1433386c0d241439336120415d843108a6050a4e3cb9f004d050e0e181431b0d0bc61788a30828728f40a1884d138e28624f4c2f1146227a24e3c93f0dce3ad41ad88b68b8709c434f848109be271c41985c307a6008c2048e5916d1271e4cd84810576114c20a84310386271a526cf0911a528e621d82b6938f3c8c4e382cd06b228e46c38a3d985e213449f86e7177a1cec3178487093d1cee16a873a9473050c4268a191b0d28861b686e69433294c26b850f143213943108eb50ac23c444694a19927e30ba4e3ced9093d240e78588e68f173bb41ee8489118d1bf637e89c70c5d1bf6317819304f20f74439414391ae276c0a189028577120426f82bb0a4609ac580878a8b531be42d486fc8f17114c15d85230902137c13588330f1603f2509c523049208241e1823d045e03923c5c2bb0902137c217803d05ce0094734826b0d3e1e2c24f81f51dc201cc088826304c2082414b413587d604d23c5c03d05ce385c291826b10661a7c24d8953039e044419d835107861e2c357823d0b0208ac4cd8d19025236da3c5c20904921e2a501c7bf06aa1f9215dc453057525c613c88ec923f00ac029473b923e09e44b841c59166071446646db8e762f7c36d8d3092f725ec13c8948852b01d403f829493d7242c24f495590fa064447348198e6624fc4aa42bb807a0aec751881893cf0f0c07649d9876e10222eec5dd0325269677d8b5e8417082c4d242378096021c11b495392a614ea40cc48113b2127a2eec8190bba203e40784891021206640c881a93b30aec01e890b00e926be06580e4921701fc04084948e771cec48542bb885e0aea4d2c20d004d262e0f3817a92a7394c284491f92fe25a2481c35513ad0aee19882ba80e707d40bd80730a7523de1ef8a008dcf276448f46e59ae2354c0c28c06857709c424084df1316073c15d83d50a763afc28442bb84e212044c581cf03ea07ac01e86e50d3e137c173802502f601cc419803d05ce00940bd82bb003201b434f805d0dce0f6409a46e7859e254c37382150786266c1f58d5d1b062bcc60b46e78dce259c48187dc8dcf23dc373888692a7255c4d2493f83262dd413c893f12a5262e0df803d0dca24ce240849e9207064c5ba890304fe24ca481c90309122402499c933091224c24aacd41111923de2868b750c4209e413d8de111ee184c47a495392a6255249fc51909ca2dd413c8c5b06aa11dc49f473b8312060c5f346e584e21204372849b039d1b9624084df03c606940128de50a121b92398c73b0e620f6c39340b987aa377401380b907051f763ee898a92af26bc4ab8dd093c7278c4a4456591aa232c1ee856493c70b544a049db91660b5445141438a1e23340a188b2934b269428789bd93ae0d5452249a58c4617444de81c5134a0d544f749bd937a28824e3c27910e9270e603857b18e925c649c83e3126d23c613c827b11e1259e4b3897112f60e9c4c5496792ce0eac1d48968935f275c4fc83a71489255e1d583a9138d24ae46583e3117d247e4ed83e313c5242e6b186db17f1241e109823c91f724ac13f88fa9187255c1aa8940910f241c1aa891a8fbb0d544b845658fba15943998d648fbb23540c988d68fa70f743e2c35513751eee3e287dd0fa61eec1ae83e3073a1502426c88706aa21fa41fc7e502e228f211bc049052a08da41cc50b0a1a318a41ac4e7142520ce1e9853a8e672ee4399482b80da074a414c3c301c907e6138806d03f2074a40fc00b0032011c02682ed065d207640e83ab073e207a40ec829074a2072402c9af13420e944ee479197860c4466446979da62d7a25bc4ed142112c603f82968447088c07e842587a61022111c0fd076e088a209c40d08d5088e2128223041212c42094425884a088c10482030826146c20684d905b61a5c3fb87ed06ba13ac25b46978bb6320a212c2230412104c23a851b09b2319a111c223115e38ac79c88c8844710941358c570826088c23a851b09b22bf446644258446104c23a84d9160622ca1e7c1dd052d088e20984250446) (ReplayFast.packedGroup 6 0x77c0f584c300921c0c3aa41a38172050c124820905ce0f4c13880730902137c4b386ed1bda02bc05a841508620f0c1f582c9059a0d640d1896912fe374c1a08c7a859b14ac10484d5059a08ac181834f1a66097205ac27104121f4c1da8044815f03d405a8116808b09c410487d303aa10c40cd81df099e130c022802701ea02d40574045841202ec02280d51086045a0e2c1c519250b9e17380b904e201cc24083cb004a10bc0cc43cb85ce02e4138807307950b9e70b81430172120426f833905cd12862c888348673092410483d30a5609c4009823d0456097c0868a1300b607f44f542e785ce0ce40058163085204d61b3813487971204173801102c606660ea81d703ea069209ac0b900e6120413881d703fa07540cc8143049208243e983d30a56137c26a849b0b1e04d20d1c6230ba20db44bb897507ba0f2a05cc45309be12040a180b9034616b46d0872911d50a4e13c856a8347068c26b84df090202e42d688510aca3acc41c41b5832206d20d1c4df090202e42d685430346050c14988130941142626b8c9e89430e642ee82790a12100a149c4d7101a183a05cc543017223ac4d988d6817303f40a185430732068c05c8655052502e607e81430a86128414982e305be150c03980b9017a045a05cc39900be2ecc72b80210171128607e81430a86068c0398c590527259c14984a08a87114c26f84810a8616b434b88510aca28f234bc1430a86137c24085ad0d2e3684394c88f10fa09e446588e311ce0ccc52145dd89ae1774408460f89ae206c2eec477193d16b6291826b1065150e2a188eb01fa214473a85658a3e146c4b2454388a603f40a185dd111e205446a44a19b42146443e82790e7616bc2d685ef1bc212842a185651c6917760a180fd1016204c26b85dd0c1e09e430c883b07ba1ca2405c4d71c26202a40ac87d04f2254c2d68de10a8a22fa409c4d7101b11fc64f480b90260d5440a47d380be018470642bb89020aea3e2c2f1093d1e2e3c58d8518da06b46a5478b8f1606a40d88c6a8f1731840d58d428c1f1e2c406459580f6020c100458783b20682178c08b05e112ae0c882508527135c4ab84ab0b29068e1ea858702860f4c2298a41109a266c5db829304f2183c49f853f0345183e6d0894913c617944a8458787a603f2178c0810401050e039848102860f4c178414380e6050c24083d505e1065e19b819685e3137c13782838c1e14ea0d1c5870b29050e0a180730506068c137848103f6074c0b0880a8347266c141826f176e114c0d182af04ea0bc20d1cbb70482068c3e289bc83472edc0d1462780422d4a141c26f00e6120407e81fb0e26074c1588259022e02c406f899b050609d431389bd08a63bec6ea86230ba224ac25a836f1165189e03982750286189c21788d512f219943e9880f98f60d0c6e3462f94020ccc50a462788a618ba307cecb023916564228c9e8b0f064c1ee8c43193d14261ec8b7487db0ce420a82bd0861050e240807304de04440a182af04ea266c5db82f187da0a4e5db8293176e0bc46b241439336050a255c3a90c4e327a0a1c073028612041378111176e0fb6529885115da26f20a1c24102850bc65ba83dd19d10aee00880251bc5050e240807304de04440a18bb708a6068e14981a3176e3c7c58142938e5223520d1c519176e068c17888ca8347230c13f888682871204039826f01fa04460fd81d680e701cc137814309be1204342811103460a4c291883308a609d4617862f1b0d0a4e240825f056213440fd8091161a10c20d1c14300e6120426f8685022238b408a83d504de148c419869f14ae383441482110199050e039826f0d3e120426f81a307aa14ec2648143086200f428483ed0b0e0f5413782a90b2a0a4c40782bb1c6d0fb6389860f00e90bc66d082f107ba230c2b584ab09da3a6452741a380e609bc240814308a60fb41e981150222068c01e82e7004a203c24081731619068e240869f0862105c40781a313cd203e0fd81cf10170ac437fc1e10349068e34f81a30dfe20a23e2c85114a626923c5c80f10160f743994729908a2c0a37fc0d913361bfc67b81231a251bfe5298bb71e3e2bb42d4c95510010fb6240826f0d3e137c29d84c90862158c1f681230a2d0a4e590829287db385c72c414388a601cc137814303f60ac41f687130b0b090414c41c58ba2276c0e243ed83d225e20a1c48102850aee0108e56852b16143e28a1e828700ec1f6407385760a5403983d509be1204291826b1066050c037805d12f6295c0b0872909a6377470680050e0e03bc2d486fe8dfb206437e8d0511091bf626b86fd0f16234c23b8b0292f70f5424084df1cda10c214ac07307aa0aec14a810b070e0d9472b429580e629bc03983d5057612040898271070e0e2426284cf09a60d9414a843091ef161450083df143d0a5601d8295007605940a2869f11ee038c11c80cc91ef23dc124496992d20b544bb42f186aa209a039c0730a46120426f826b1066266c03982bb0286148c24084df04d620cc1788431082a105c1e1897a935f1b6c3df497b80de1a7c4bd80ed022a31524bdc69f00ba09244bd80b5138d25ee4d780e50092009a178c0730576050c291848109be09ac419845307860bc2495c50f1df618846f0859919da18bc4348e3311c918be3178b750f162932178c1c104d6)) (q (ReplayFast.packedGroup 6 0xe5a08fc089018e001437c811f0e4d086e23d8c5a823f0e6426b8b0308f6117c38e40c781121b0400286cf018e0f0430740898d1a1b4c04483ef0d82012408f86b907be031c1ac8cd1024a34b210cc049008e03aa08fc6b90cee02241f784ef018e1b0402586cf0d7a0e8c1af8d83023e1aa410c80bd0ca5086635e86c1002a03fc07b8cfb01e21ab47168cc50d610316062821b07320124023851101d50316360821b018a0e8c35c40c58436031426286c104be08643a0425f818a086c1cc8049008e03ac53087230d82022402680490bba0fbc65a838f1a55086610c8722844319345184219873208641ac421b8436088406386ce8443031410d82210d82021c12f872309f213f414b85c30e4e09ec002860f078214446cf425f84be086c36083db0e59097e36083df09f213f427d86e3000a183c1e083df0e8a012c024838d0ca9088636086f5018e13e437b83df0ddd086e10d86c10d720f6c35e421b8d8203142718dd50c42378435c821b0a06140411086f10dee184c37942218a02138c6ea862b0bda047426386d30ca6156413c82750d5a09ac12f8a070d79086e10d8b9e813302641b0839684371b042718dd50c5617b4110811d0d72188c2e880c5098a194c10d80fb0d69086e283821a84430314358421b8092011c74580b119c908661ea8b7a842f126c15840fb87aa02f456840c58d721b0406282190d220f641d184e31baa18a431086030b3203ec2c785010d5213fc36484e30442086c25982750aae121c21f40fb89c613fc36485010d520f641c985050746375431085990c52180c07d8275050a1ab4103c205043903ee2ab84870885031610c86910d821ae41d184e3009a012c2c780c51afe2e7c5d183b90c421ad42ec835b0729031636086910432163c28086a909fe1b2435c83a309ae138c02580471baa18842cc85d901f60e5c0628a6d17e215242a68bf317d210d410b856081f712d41c88220818b138c34886c10d720e8c10c84ff0d92140435480fb0d66375431085d905ea0e5c06284110d6a081c28d86ca88231ae434886c1074608642c7808900960ee41f48d82840f0e8c26b86230c421744390802f00a615b42ad8207082215822c7c5010d5213fc364850582e219d210cc6910d821ae41d1808907de1b4c1ef8505009601346c08049199e15646d8821904821aa2282c6c10d721b4c1ef808907de1a441d1850700961a5c6c1804b009233040238bf10d722e7c2c78327048235f42828433056d1a5e27186970d92140c354811f06b60e4435a804919a20ee45cf46978876064a08fc5590432047c5d146918d821b3c35c80c709f20f7c36946778d821cc41ef83dd0e2d195665f8690871b013402583df07260e343a2869102e235fa307c6f907be1c2a304c3d51c3917763a583df0e45170e36c83df0dc516461d485ea8b1f01340258d6d072635ca2bdc04b0092159626884c30475150e74484408a7f081413b821c882b11d42f986091d1a104e1738159031e073a1e5c6230ba21c821dacbf708610d66087871507361ce21a0c44f13150ce623a841285cf11d479e42cd8a421cda164c4750ced06be27e8245035d0a7618b802f00a50a5626c898085070bcc6d741c59c46119c29b849e8347123c5c9416d87ce2bda0a1c289011904d61338e46823b04ec1fe410d819608ea05cc08f00e902d613c886c814b25b4244896e80e7020c5df404580e602e4138804507aa3162022c453017209c40398481014a074c0eb8147016a043405c8073090209c405281d3008a050c26f85ad0786266c08e8259137a0fac3ee88f70b8504361e980b900e6120413880a503ae058c0e981df008a069c07f89bd0786266c1f588f71b36360c63d81a3182e27ac02d40a5817209c4039848109be0a0c1e98045137a029403983c313360fac14a880e814b10bc05c827100e6120426f810d18aa0292086c10d090202e4039827108520aec0cc410d817205b4240807304e207541e981df1c2e011438381a7028603fc26f842916320f0c4cd810d067204d2022c0b904e201cc24084df008a0a0a05aced501690296052848103aa018426f842905763b1429d41a3830e15ea022c0b904e2069c039848101fe0f4c02281c50786266c63a81a302c202d44af8c07031610bc4c841a38902068c052422f882e0aea0e2c04507a601cc0e2816d0786266c63a8db3068236a20b6cf2d02d9071605c804507a609c4039848101fe0f0c4cd842f0347069c0ea81d703be2c64086cc071aa6270c0c28d70808b0f4c4cd814307a6011437e8957038902d650c81d2814b12040ea81d7086207d420b81a4808b0f4c61780b904e2050c12482090fa60b9c1e980730902137c0d180450032105421883c307d6266c41c82c90c460b342e88359098a0b1405281d3016a02c4086836f04be1b9c62940b587a60fac41c86230ba208bc0ef862b0bda0b2405a83b5022e09642e1820907a6096411f80c301aa0f2c29f829d0f76343c0c38bd8879718646048d77147236f21dac3b516ea0a741fe43b58dce0f741ef82d5134d08be5108dc6816b365463683411b31029624d83530b7501160d184e50172050c124820905ce0f4c29580730902137c02283c3016a10ac26a8367014a03d408b40b5841209c4117822b04be043407a80e5008e02d2022c20904e207540eb8431008a) (ReplayFast.packedGroup 6 0x18c45b740e981d22a740bc80d902bd05e62988851154d057e5468125152503a61a1833f02be03a40d3818b01fe0d0c03e84e102f2070c06080d100822c4c0928ad283870cfc1a18abb06622af20bcc10710720cc4589415f96da0cc45b9411b871e1ce2074c4dd09be0c1c232809f062203a41888317060e137c270833f05ca2e2452f8b8681d310cc551844d1532061474e8e6f0d55032601c80c0813f027c064830701d2070c59886310ea903a61838833062220a2064c09f00fa13840d380c901d2046c5898aa1031603fc083863d1575046e0dd86b709be138402182ec81d313845828b31152e062c07f81071562032e02080c08193027c0e18b31007a2c1403e84e10192014c0158ab10182042c0918ae88193137c27085770b5615e459b832705c9027e0fa81fb005e027c06481c3062e014c2bb80cb067a2cd2065c1c30b5639dc7968b38819307ec0fa809f005e0d0c54b831703761adc02985770b5639dc5548e01067a2a9204fcb051d7a0d0c549409789be14cc0fe84830b76172402e8ef280fb137c36380cb013e028403e8ac702562ba203ec4df09c2167406580a1013e01f457c812b15a501f60fd84dd00fa092410a80cb01be027c42280970a6203a418c86490ada15dc2bf85ab08121cb40648579158503a603e80cb01be028404f8aff02562b6a03ec0cb013e211426f86c71656005400d85bb009e008c00784dd09c203ac03e82eb056e2db2065c0e9108a137c363802103ea057c06580d9014e05e4585811b15e22cac55b8b41020206143a6415f89be1b1c00a801b0b76008c00784e102be2b1c0998b3906920bb459a833d16610ade18b82b70539057e26f884501d2005400d85bb1202008c00784e100fa0bac0af42b78aee16ac74f83c282bf137c26e849b08ca0b4c0af856d0c923a7414e8311169211345c3415f89ba137c23284330b6a057c15b848b068e11345a6833d1691122e21981330262122c2ac874909ba228215bc433171a2d5415b844d17290b4e2198ad30e8a0a74226856d1592057e73f81850d5501f6422802d012e008c007802109be13840fa81a7060e0c8c029856d0ade39fc176849b08b205ec03e8ae115aa2b2421d874480fb01f45a48133067a2d441a48b4c80fb160c0168185027e057c03e8b8705a6157a03ec13300fa2e345cd833d06922e5a074c901108a013c26f86c703f62cdc48380cb01d22b6c10a813115e62e0c1138b4e920f137453b49018732230e298885188121d02422c00f0a6207f4422805b065a21440f7888796162ddc1fd872d116d214629880d503de1d0441dcadb024a2c6a3a0c7410e5b1374270872d07360e8c458472d89ba20ec396484d869e03e2422c4df03fa003c0118015003613840fa884305da29e419e8a8106920232421ca6302522a1a41dc39f11a920e619f8107162d1ade01280130d6d20d61728aa08c6300f4318483389be1384172482995422e1c708833f1711206613d8970902b24344a5827712f9204e4a7891504ee260a407c0930dd300dc02d410388ee286a031c3d303dd017e0c8806300ba018402f806718d230e419980f10dd102ce059810287670ecc204461180ba0184565427d84fa18423fcc33308ee32b41e4473d89b2331a155c2ab18fd04166238cd3020a323a356c105189106b639e86ac83531fe40d68ba503522ea20d6c1ab035a2f72041c083010a0a42406c27f0ad5202e00f800d05d109860b4806100be099c13047f9974e2f6c0d88bf48fbb009401182128f7707543c2c0911d011db616d88b08eab0c44599474f897e14cc297806100ba1f4c0e980848e970c445c7474595aa0adc569474189ba13844528aaf116d1cee3d288cf02b61fe239cc739073214c426e8aaf081222da39cc4e1114918162b486048e63137c01a816b028e059c299852f0d3e257c0e9472d89c222a2394c40b19ad1c8e23a8e90821f043c391463189be1384318472785ca29e238ec53108111c5e27a8e5c8e2b01b40eb470b8a3e37d2383c4e104e22c02381c01114fd081e0b882068dfb04ac091812f19691be6012801d002e004413589a88def0a1c15946f587a603da05cc5350a72074a018c0310171159e1ae840d05b6071c19985668cfb19f41d58b628de701041c046ef8e420d6c714469786be3bfa348c6ef0d221a5a378c1b11c1d046e299853102351bbe08386968ddb041c0808c368dcf264c498827f12011b8e0f181a48a7f13d40b8853e8b43376c13b85a084fb193413e46d38da604140808c508da731040838cdc8d5b1ab461446a98d523082081cc2b191a040c64e46b39912040c64c46ad9936040c64546a99902040c6484697989a040461e4691820a336233bc15b11b919ce430815b0fd9195601a8bb48c9300b4029460f85720be22eec02900a5170e00785c284a7081412945c380460ba22ccc0250046241a2c7c3d113b1158668f8d1c8a0b1db43a781710f0907260e487c70861140e15e8e008233120c08c44b583ce05fa1fec3db07f9110e29c83828843180c324441384820aca208c40d0bee181c2098420879709b474a43c589061a121cac39f079637b21c8c3c519dd0e3608580f686c3053c0be42f580c201740e68672823f0eec6fe40c78906381a044c6c10112031c08f86d307322e8c31083df173e176427483b90d6a0d6c2c8825f824a))))) (q (q (q (ReplayFast.packedGroup 6 0x472464c24901cd22f602e81cc899b008c00980c084a7385c065415d84ee094a0a8c15102b90bb626384bf099a134c17648af81520332165c3db06be0b2c34b40bf91ee28ca05bc0b7017e009a446c47b1a7906d623c81b484471074111439589760e520fac09303e904660fd811890cb0ef438e42f787160bda250c5070941044624181108c6b11ec31a481b8902378a312c47b0c491d9e1448f3089431394250411184da0442343c475163913261338e26828f059c0b5814701710ff601f8e3c857b00f415e82e8854f0a9c29d438d898a1a1a0c5c38d061e062a1c6c38d062a0c6c605438d871a370a1cac4c309a2132432441e583ca05fa10dc39511a61e04473821b117a0e8c2748dd50c5617b41fe88c88cf70b6c47946218dce075a10dc78111ce22f4274862111b6206c769821a8c430e544698865111a1884457813b0ece0f5405e867b077238e2310c8bd10ca0e54469878111ce0da431083db119123ce627850e8f030e543c0470789061c1a470c3df0e41227e27b82f3081605c42204865872a234c43288db08be19ea40dc81b1179219645e889f11ce3b4c23d8864913f115c47088f3048e118c09a889f14a61eaa479c45711c221ec23187ab113d20361ef880c91d3123438648c384ea0f2a432c3950a8e234a428c2470e2520e624181fb0dce0442310c8af117a13a41ca88d3111a04e42c845d986b613a41d48dd50b22097e31085d904bd206e1ca88d307460e844738463113d1ffe205865c8f7309bc7524721827609f2326c4ef04f23b1c3268e34876f06bc066439788161c5a1cac397080e0e641cb83950d022384390889f077e0edc47388bd115e2eec70c43958f720e5447347b994a61c8444f845d08ae236c47087ab89b2102c23d8e050cb91c861de839708020f44457846311ce116422f88e11a2a236a366c4e11d090e561ca88af07a20e5c5c04395872a0b5416d889f08be236a1cac8e9072a22f2365c87b1ce90e5e41c88e7072e1b2c64a88ae8d970e5c1cc856e872f1b2c41c88e70f7218842ec8de107b20f9c45e88c911d213a41af8e4902620e5a365c7ab1072239c40d87210f7218b42d9849f03d61b2c3668e230b7622343ff829f024e3b22390c83911ce0f64243872108120e64428872108120e6441c88e707b2123446488bd11c20d7c3dc86210bb239141de889e8e4320e447383d907a222bc46488bd073e1ee431185d10bc61c8419e8b9890a3064c47448459e3e316a41cc463113e20e422e88da907322f422b88e105e6102c279865d0be2173422087ab02e206bc43248298a6a102240dc8bd1da614d4239881b11ce13a40f7889f074a316a40dc5350b8d1ee65d188bc855b09b415646f183061bc22acc47508fa206a26dc129024e1562235c4d909b626720b7c33302de11aa3aac40b1b151d3626d8dee8e9313ac777474587462e8a2a2c2790a891cb671181be8dcf059c0b5848316491ade19482e4892713fc1f384930aa11aae3288cca8d230b1c17e465791360b6c44946058f72181416a87bc8c0b0b6c3dc45a7836206ac697446d84ee09fc4b9441f8c3612b420f4207840e181438b425188da169c12840a1814203da324c2c7060118f647888fc8c3f23dc52245c98b92187c5e881851a0d187e0c48183179917266808bcb030e33f22dac4830cad163646287a30fee1bec4634583850a390a2bfc4ad1bd515e627488b48adf0f44204455f97620972245c267055d113e29c82ae855b07ec156438d83160c5c60942b7873e33fa0e1c0a1071906fe13782b0825b092428980e4809f070c15b81bf173a04b402780cc85a7153c24a40578622015a0a7c14f02f506fe0df8c1c825b04b40e1c2d3183104b60968c27184a08a40e1412d814e04b460d4349834a1abc0cf414d8d5e053413243478aee16ac73b434186122b02176cee503490b4e0928c1c8577011c049808c809f307402780ed0452049c61342b781b230920dfc125037e30620facf1700b5070e60e81231d62306a0dfc0d5184906560d1849e83170c241888c0c82f31a4430f415f8dce258413b892482bb24844c7827712b905460a888ff04fe24ba0a8c27b04f223ca0a0c6e704f609e447a412b96620d0c54b407d804a054415d82ec80a3014403e8a6300fa04ac07088c3163504ae03e8b0a82372cdc563811b1665027e067809e81f310141e140e9869e0d04227802501f101f6028807d01d204ac06c8a74825701444618a8481d301f406b871d01aa221a04bc3fb061e0d5a03ec051012e027c07088c300f9027e0928acc812f049452e407d824a2b6a028c4dd03f6027c0288249042a01f41138229012e2bcc0928ac8812f01440fd84dd049201f41138215013e2bcc583407d80a201f406c8097158604c4587409780a201f406c8125024e2b3a03ec0e9009e13740fd8051013e092404b814101ca138403e80c902160574561812b15c90576074804f09ba07ec028809f0492025c0a080e509c201f4064810b024e2b3c0958af482830854068822d15e62aca04bc1fb09ba01441248215013e013c29880b101ca08b44288af3169d0146585809f01d206fc5ab814100a206145a0849b00962df404b856d0c920a74183831102be2db204bc1a70b1a06540948469012e2de41a48b7280a3027c07481bf16ae050401681a700a215bc2c1815c82bf) (q (ReplayFast.packedGroup 6 0x1ec4404847d02b607b42938df50b1609d46eb859f127916860ae80470bb225ac49d88230f7a17dc0f685a10322272a0aec0470bb21484383810908ae215c3af886d112e03c443f889d02ba1e722fbc109120917ae0c88c1e8bcb138430445d98bb222822f0c70701f917662ec810188f604022ecced3036a22522a3c54711290b9e0c882e68bab17c42fe82e68ba70f5409045c98b920cfc19e8c6e8b93369c1a18c7281070a1c04181428b7f0b3c48345bb8b320ba211dc20b0475164626784d311a515f61ea89d884bf0a1412f8e1488d7154c26388f2843302b407b821114c9011e0238892836b13a47774077812201da023c047036a226c2358ed308f6186c2fa85d30afa115c10c457d8cae1cfa2bdc35b0ef90016002877e8abb001432843fd800a0ff205bc005016d1266002872c832b00140ca4467800a26a20a1c0050285071600281c4834700140d1420b800a082a20cc00508cd0f260028e64871b00147674371800a16ea1b7c005153d0b260028e22811b00140464027800a009a0e3c0051bb906d6023899b08d606d40e3425f9e06154a0e3c047038d040623b89ca808f097c22b81af0592011c44d84f9051a0b9423d836f07b204041ad835d134d040616d810106e217542fb873f113904060bf8857113a225c3ce81710e7e342c2f881011e550dbe1df84068593097c30b875e856f17fc38b425f9142226c2358ed308f6186c2e982b71129093e34a8076836b0b6c23d8ed30c36398c2e984a918b606d210cc9c11d5226b20e3ced3139a26fc4e584770a8e26aa0dac9c51d5226c209bc2db0832129c2548661038d043e4468d22818b0a1c3dc408988fa11d441240878e8606d42fd4069800a05b46554047808e11ac0348999133a26840448853066604dc7834069808e11ac06280691d3626e2034c2db08f6021c0348457139d03164db835d018a1a041ec8df3139503164db835d1392272c20780c510a63c1a062c33308ee3b4c34c408986be265a023c46b1da6011c4db8999137611ec30d85d3056e269a023c04708d63b4c044847b021e26844d183330c7217a4062899f0d020f641e484a91ddd043e087868107b20b6c23d856713a620142f2410f88d6043a09bc4870e79043e1ae82db08f63b4c0878333081a159c16480f307b217c42fb84870aa217842fe84e31e2611bc1278614821f3b4c39489ce81e70ccc48040c59da615f2044c04708d63b4c4ce89cd06ba272c23b8333020637cc1ec86811392139c20785bf18ed011e49d8941127224d416d847b008e1792043c2db0666159c799890080d33b4c394405584da0ad2026c4e71ddd012e4d182db139901266c58ca719fd011e49b839f1269002e12c8e72800b001400582470016086406286d50a2900661ad874c8017002c33a401788f615ea005c00b173d00563118cf90435002e2ae800b0d82005436786b50d7a1ae41ed85d8802b013402383b90d1a0dfc197400b8092011c00580870016157400c80170772116422f868d0836001406282410772022427080f3009a011c00a80170096084c26a8377065d012e13384990d09002e2ae86c100d2002c00280c5011216440258241021e015435c86cf09d204dc2f540558cda196c32f84e90a1e0d6c12f805480970014025804707b2155415483f90b910d660c18a6a801701a40248047002a002c38d410f86b2043a034c55d01121644329838d01be0dbc002826f00d204822c8c00b002e16440b24653800a09bc079804b008e002c00b86530a762d1c5958a75030a2d02329c00504de3b8a2c8c00504da03cc0058017168e19e210cc3bf04310ef60f8807486df001400b811914e60f2a002c6530b2200141b782450d9e1a743628b9f07720ef436084e708321ad2329c6750d72164436486c1002e002c002836f0d3a05ac122804b008e1b3c36287450746188c31685f30b661bec34986530dae198a329c4830d620dbc04486dd0d82031400b800b0d3a05ac14f82a304ea04ec2a986531862126c33f46d78096011c0c4818317dd1b262ae8b9e8b231644364455d8766157234ec45f173d19fe13881ce8c6f086c23b8eee8b2311645cf436f86de2e7a2bdc51d0c3515761de838c883311ec31b438d88be207a1b7c55d000908de23d8728800b001435a8b9f0092011c043c3b901d5001600286cf010e1b045cf83bd0431021e35c835b07522e8c31185d10d3a0dba02ac6d90b2100160258049000a0e342bd841900aa08da002c6b1010e118c02a82970dae115c002827b19710016002804b0e0a3a3c33f46d788c61b5a490c4fb0a29015602a8dfc922b06245f743b387a20eca36cc4e909d61b620f0c1e105d924366a385131a95241e1ea838892030b2447fce7906710aae019805a820b041415548fd9b520d0c63a4105820a041c0808c348f0701ec02d41b58b2606d237ec7950f060f8c3bc46ab84d20972328c0b70709170632886ab068630ca220c0c3024a1bf40998ce2884700d40b5431d85b2102c2ea85f70b82180c211831d030a1102084c24509fa04222abc03b02d50bbe17785568abf0bcc0d642658abe09923bfc0610efd0006188800091eb30fc51d48f3850a239e133825c91b71ebc0ad880290970a140df48499092212c23c8a4891a71a44228415d82ba336c29f472389b21c8a2f6c819128504762aa85ed07b2) (ReplayFast.packedGroup 6 0x40a20fc4d7083e129c2528cd68d7314743d546ad8a3e207a2a1c8d7026e22ca0f0c40b0a85054e0a981e08003061c00045d18a421792034c48300d11436277880c84730a1c11c44eb8a1a174427585ed850e0f2a275c5d10a1a2234275847b0bda3b4443d8eee89d717b443b88610a3e13ac31b45ed850a0f2a286c5d1111a1ab436e88e91c5617b428686b9009a1ea2286ce2b11d221ec286804d0ff914360ad850c8d5b174444686ad11d238ac423884a8bdb099c2f646ad911a1744356888d0ff6218443b847f0ded1ab6142859f1c561ab442548e786be1fe22dfc3990b7d17462e8888d11be11ec469ca53179e3bba292c26d03f639f2286c52509ae38143a1821a852b14343118519052922be01080f68a5314a420348a587560b54257488d88a62232002ce0b0009225e78f8e749127147428d89ff14391c7e27484e70e3d082e17182df06e6140429084df041610a426a45d18cda1422257c4d7095e188c6ea84a51d6d12be2e884ae911b19b476986931ddd1bae18686eb17c5104e38682870936104a436ce6106620d4a429cf0d1011204e06e8812855f0a1c15747678ece0682425ced31ddd03c645a80f10ec105066a98c0703123642044c63d01120bcc0a048238a72075a40bced31ce912be25785ee85470a8c357404588be01123a3c2d50ddd0bd602e870f0f160bd204ac49b0129055e26a8157038d1cbe1a1833d18bd1bae1868bed03062ff204ac095034517562ea87428b37120c2a6854f00d114de24185368a7f17bc2cd853e8a8713d40b885430df508760c1821c8da7056c40f416f81e20d7c0b742b7881a105415b423785b608da27bc4f7122613cc49144f789ea13dc50845eb88f217aa359c0cd01c91a0e0b880f119e119be40b86828097208c025463f89b218fa02fc7470cde1bac352805f0e5d0f1e36986b3009d015e1e38b210aa500b60168056908f13a42738a08887f102c21f47218c26122420a864482ab0f7439040a1908e0554050472989b21ca2050c0a11949211e0508e0c90832f2418b8b4a9073274c19989ba870f14e41c3482f873a1dda416c08b052d20964fb89f5091227e2409c031024118f6409863d04fe23c449647bb8f76073a411c2d705aa27ca40ac81511f609e413d88ee903f1364666461f8a3a147c4a840bf91ee187c05f83db142d206624084308a5b10bc23245178246049428b8e670a591ed63da87008e171c2c3f44817862e0c446c948119d2e3cb457b48098902105c21847b5820a061435447178e2e1ed23d8c7b117cd1e463c8831706122f12402cd7f061235ea3dec01306011ed66d78311180d1ec61888d6c8f03303c1848c1483ef07dc154819f11cd1dfe5348ecd05611c3e3bf870f17ca061c6a5477f9ace245469a477d97ca0c446ac475f80820baa3a6c2e503151cb61888d4e8e371c6c396444b88961a420ddc1bb19091d261aa88468e8b2f8c1848be08e7b23fc3a1472d97d60c245f6471b862e0c446bc468397f60c245fe40078d06001a38bc31b061e300a38aca9b1db23c1a385c3330fc11c1e0ad80868b9f17342e746838d062f1a382cbd317b11b7610d86dd08ee135c78086231d76142a36ec6dd0435107e28586231d4e17cc20f46f78a3e1d22371c69f03ad0e7e1cf810e8ccf103c24487168c23120c33345378c220dc438a808c83c3131c37181e10aa50ed629c853707691bce37983ab074a2292379c895073e224a376c69f1632075a360c6c1114a0e8c454434586660d1236ec47709d63bd2079c2db01e51b6637084b5093d1b5e3cd815b0fdd1b5629087068d9f090437b45e18a461782041c285010504de1d481368a4b1294292407d828a01f20f0c25503c108c611888ae8d9b146c5b8441f89b2107a103c4f5040d15fe26b876882df11dc0b745258a4a15fa03ec01100f91b2623a884088cf39ac2334591898a1642362c4830d991b061d48d448d7b00fc08b46ad89d6139c48e46758cea0ea4690415f88ee28da0a0c14102bd1aa635486ed0d5a335235cc51f0a361ed2358c4e70d6115662ac881713191ad6417882d08f227c22f5c2050bd51ac627484eb12211a760fd884a8cc319840e744958286125234cc3330322019c63444af895e0db234ac51f0a362042349c4e909ce22ea346c84d155a1542340c09115b108e62808241047119fe01d803f02410a3e14784910d4519e662d8f2f18c50a96152853a8ceb27bc1d189e08cdb11dc10d466388fe1fc2330c64303a5197e1ed8a3e8cb709e44c246578a6a07ba293c51f0a4d194e13688388707138426a852b070508ce11982388aaf073c2ab81d28ca3003c037872a8c2b1bcc1c146099c5617ba2fbc66b06a21c32086c20d021917b61438ea48bb3146472d45a18a32146c52545278a36256a236cadf0ad5104623d852684fb11d4208427787ba09f2044c08911f202242368928811317b413b88191211011e02385d91ca20222151cca3047d057626c8cd68113011c0ae85210b4217dc2f0889b011222643af887f09b23b4c09d85270b660a8c3ce81ed0fe117de2ec8047077615ba2d0c5d9008e057429084830e0e09a43668101113621fc26c826909063b4c3af88991b46187413a8e31090e126c208878082bb1764023810910fe05742d080890bee215c26c82770f3a1fc40f6870a8bef1364769892911da))) (q (ReplayFast.packedGroup 6 0x1fd2052c2cf083d02761e980f0813705fc27f86a0813321343ee8f3680a711e40c8820504a100e627384f4805f0d44169402d84b21bfa015cd09025200ac6b8803919420fec01683b117cd00b60758d6f049a0cac017802c805735cc0898139005600bc3d8802d8d3e3192015c0fb1ae604540178c65007a017409c8895022635b40758d6f057200e465080cf17ce00ac029856d0b6e0be42798399005a2d0459f8b43168a048c052812719de35a40538eb106de08d46ba823d086a009c09e855b0136027431d8098819f033c08a4139864e04566b580eb1261044e0758d6f0e6a0932075c93d1e5a35ca069c3d105c9033e01683290dd1025e74184cc807303ac6b680d31ae200e4016830f012e172c2b88ad918ca17740678be6812f03ac6b680d31ae2025c68440eb81d6319419f82bc81d700b456c8039968a2d04075802f18ca00b401c83bc805f0d0c6b58d09005e24e2067c0cf1a11042e360880c819f033c07dc125197503ae49e8d7301d635ac08580fb005e3192085cd09127a35cc0758d6b005e3194085892681d724ec68482cf01a603ac0928cbb019e382419740fb805a2b62069c0d31976049468440eb81d600b407d8ad9126a35aa075c0eb01f635ac49a802d168a044c08581150b6a29ea075c13901d60f0a09ccd7101d6266c07d8d6b1bfa04e419e82d11add04e66b985071ae203ec6b5802d1a120fdc17b84571ada0c0428a801309fa016c00140fb838a03ac6b8899b01f635b41878895027223fc00141c581d60f0c22e82e481f703ac0208a8281d707140f980eb01f600b415541f3838a35c40f9831b019e2f9a0f9c1c51ae203ec0f98d6d1c1235cc1fa80bd14be35bc6b989b519460e420f9c1c51ae20c3c07d8d0907f6226207dc1c51ae203ec6b582dd1ada0cbc09c81f285bb0cf415ece111add07ce0e280fb1ad60c1c6b8836903e635b41928be7057a0a720f9c0fb1ad60c1c0e28d7106d20d040f985bc81f70c1c0e28d7106d200b41bb82dd06560c845f38d6d063e319407d8ad8863f0c7c1c58d73067e38046b7431f8bba0af62b981f38bbe0ebc1fd8d08838b0df46b5802d017a2b6449a41c39de212a2016c02d1a12029609381251ad208c465d402d805a35c40528be70d4e319468483fb15d600ac6508123038633ba052c08f18ca24ec49b80a482730e3c0678cba805b24ec0168c65068602966b5802f867e140c6b7402d889635b449d831f011e02445f3802f1ad6029401680530056328419385a2814b24ec2258d6d005e35ac18f856d0aea15dc2cb85ab06ae0fcc68480911ac6023c18f808100f60c9c0938d69127e35d40e280a51ade0af4217888d08ba26ba052c5b70c1e10cc09c81f3014a234c21786da927f153c78e402f811e2f9c18f802f00a615dc2d5831f067a0d5c6b783f31a71249e0918cee889724ec0408b41168a0c8c2258a9a8d4f249c04083430d4e35aa016cbe70db600b4698493d8252342249dcd09127304a46b94927867e35ba18fc081060e0c7c6b88315061e35ac5448d6c863f249c0408939063e35aa49cc31717ce24de047893586863192498c33d1add249e3d88d6d061235ac0478c6501020cfc3538d6e8b470df4498429189f20a442a945639cbe189c1b344ab8b4612aa176c3c905d9145e28b856285df0f9c177465387a609bc088867f0ca51d363a6804689eb13d42768926926310bc17242f787160bda497c5010db90ec60158aea85ef0c2c17b85bd0bbe0ec23fcc35f0ff119de3d6867710010886110854484a309fc128487f84121aaa3cac4d911351df63be831b061e2f8a05ac0b510fd1dbe3b787790f2a19343b8492d88be120449684311632127a496c95f093d1bc64e889d70912274a0bac13f0de2060c0ba46d78dae2222495c0bd12561b54529847b0b7d24ae20e8e2b0436146c2dfc41f0b7e39d20d0c0fd0341235e46b879c922f28b448b81710fc124a63818eb8924b01fc1484923888e3b6248ec45d008d245612b8ec282973c9c0a542c7858e1a32488c07f05222562484c18b0a2219220e3c1c70709241663c8d590362365a480c1e5096a38c247fc4fd0a2923ee54d8ed90aa123e61808dae841b083471247c586063b643e244a5881e129247bc3c7061206b23c0c3c701660c2c0d644178f020c4418b8dc482c3121420b8161086123c616a89ec8c270f7c30947f987b61fe21f8c2f107e101f624081c900fa05ea477c40f0ff123b620786cc8c2713bc3098421184523a627488b8847700d406b823a8e3305ec793814e828b051438c48e789b23be246bc15b0fe1234e0238972855f09b415748bd87be13bc749856a90e31e8c0ad87f68cd717dc1f4866a90970b64377423789b208da423c35b073a28a2377c3a709da0bcc1ef86ee901b235455788b08f8f355418887448def140437b47a98e46086a37cc19b0df11c664c587c7093d1bde14587188da7018445e4693806e0baa07ac0f51c1918ce17e834d0ce112a61fe84a7804a3112081c47d0da503c636e80f10cda06d408140f181e2223479d41038cda1424078888d09ae283c505851b0c663bbc2fe84a7020512961f188e68373019c0dc40f1894a11ec36e80f10516086c28d8eef0b3e1a4a252c47b0a12234a081c4a90a02135c2bc83331ac237ca078c21b10f611ec26b8eef095213a443888b501e2) (q (ReplayFast.packedGroup 6 0x38fc4318dfd11ca11ec26c8329117a143413388788227248445d4053924222ec02989211bfa38fc43188e501f60ca4743827504fe122c43c40fb9c7e000c6fe8e3f0225014e029892101f622b418e846308ba227446c884704350c764908053117503ee05880fa80a702c407d8345063a24846fe8e3f00a60fc43e7405380a602c471f836d01d9014e18e83451c7e24841cd802b02e2099c13687b30f2e014c3e543f182e200ac1cdc1e50dc20aca1a2c345063a37f4460839b06521ebc1ad846308ba228c46f889f0b9e11c21cdc345016237f418e89211c7e10943b580ed01ce3ac41cd87ae868b0d140588dfd1c7e03b4089c52902250e6e0b885c7089e07440f286a8868b0d14231845d112a22e416c88b90a3211ec394436d856a024c089434586520e6c1ad80b1063e0f7c2a080c301cd0c7628a80b109c6248471f846308ba216c431879910ae218417980fb10b20d6c1ce82d9063a0db207dc45d0a2a131423183850b8638fc07d40bd86de0ac204ec0bd013a057e2be80f0813b02f4379809d03dd02f6360815f017a03c20afc0f1112622340af8e2b0b7e0fc20afc88d0732241c167889309ae09c42e9806502be18740da85bf0b8a282c1a289fa82bf0fdc1d1847b02bd0fde23b847b14150fc64748eee800b1404134828b0f123444002855287db068c046855303ba127a1e3c447152a3c1a148c49b1c62077414843bd8e2a001a1d8c48302cd0df625e837c85db018417643af89d219f21cac46312390e4635884f684330864739438f8a3617aa17ac06105e90e2e19586ec81431344050437d899616421afc2710a6d0d0e4eb89d311c612944dd43418d8e03da19fc83f12350cde217843902210c86344818102310ab615681e500550abe1bc82e48487090c15742d384360c8444c832911aa11dc16988a511510b4e00a88d105a60ca446a892b01e10ca600a845711a10c8600a845911a10c7e244821a858709d443f4015802a0ca418f885f0436103c19088cf0cba17c42e682c30f490c8622e8014863f005422e821b081e0054467831f1152362c2fc85d706420ca62318898864322a45e088b6863f042400a42ef88ee33ca00ac8d509ae005477e42dd8e5a2f7a169c453119d0b4637d8e890ccd0b0e44f88b685731b6401541659196059445f41698cd605a2151c8e70c45094e2cc8b3a83930b9c10d41bb872e3a2439f41658d2e086a09cc45d008904be00e800d0c9e0592034c88d00d1029e2448667084232ba034c45d08a6238c03480a705e622fa053c45d02722282034c069014e0a8c338845302720b0c1808e6100261e142e484530272029c03482a3080e0c041298671090204bc18182dd004a004c760808b099a11740dd8785004639841cc84050a7207240f58249057232a417742b981ee294c56b82b9043611dc33c42b991420ae41e383170e010a8e499812f8272248a053c45d08a6223412981c9027201a4097849b054620e438582d1014e105a168c42f1e1a262c37542a3825e126c2408f2300d2029c6e6412f80d20fcc09782a3014e373419882d11b890a8e0978481093e072460883ed06622b141518c0a825f120424f80690ce20724097833f067a2eac6058091087104be22e888d0e1604e441c825308a6120424f8341039201a405384171b0210bc0c28d5a814f120426f8129025e04cc66f8cb1014e395c2d68ca285a30a7418b8ae685470d0c5d5425380d22f52115c0cd19c9072609c806909021a7c0e4842f12be101c79180e10b91072622e888d02721a7c03484050b1e101c33880dd01c2072470b86f502f21da20e4c069080e038424083ed027206f634f85c8827301a458f407d84120a8a034c45d111a01a41ec88cb08a6238c45f835f11de086a034c06908a60f6422e86d10e3e142c31185e304361aec34b86be80d301a418f888d08ba120422988e308be3cb454d813907ce0dc41158409037a10ec01581c90db2076c105807c837b120426f8dad037a16b42c385a91b1106f603b81bc8457114c22f8a9b11c60f4c1e88077068200ac21d8dad037b0cfc638413988a6117c54d8069063e223419b832108ba238c79683d90de20b4c17983f102720f441ff8825073a36ba09cc1eb0e6e09a40de8d891b5a11a409c40698642121c18f888d066e11742c782490902114c471845f07b2137c54d832903ba08a411582d107ce01a414582bb0b1222842c78253084a037c08b8e571c2e0da642081250f21094e2c782730a760ffc072825303150b4637882d110490ca624384530642223422e858f0492238c22f86a3065220921a0c1db00f90ca637883d905a30b4416982f3073a1d1a190c45d063e22341908328866f148422e832988a6240a190c3e705910c7e243893285f3086c24488ea85a70b4c50a42f7866e380216ec3ed06a621b41ca843085a7103c1688a170c5e11dc244865885a313b42798a16827304e450a42bd8f6a09940d641158ea2045437542b98dfa1dba155c0b3062a0f1a132c8e30fb20bcc3df42598ce61e62128c8db11bd093633b8b2a846b087c102c73b02761b5a0f9c7411509071624385d4823b04ec34d850f04ea0474315415b85160824132413d82e200aa09cca55132a19344b141158ef20bcc3b9411388c6016c007803301f703340734053881e122402940eb86423982067c7a102b6) (ReplayFast.packedGroup 6 0xac17984691b610266240845f0f8a092436e892d013210bc68d8ef70735026647180991aa236b46da8c0504ca10ec0c4802b0dc2363a04cc8e30c5e20e438582f31a9e300c0c2818900561b846c64085912a274c207842c80f3021417082e309021744034852109be114c22e84290a5a223403c84c509a6097c0dd876700be055c335817e812b1ed40d6870101660c4c3ce4079812a114c22e808508520b8444688e31cc212042e882e300f20b7c034852109be06ec198809909aa053c176809b1ce6045402d8e0b11421554041855f0ed104564718e610a5a174429081690a7205e42a9849b057a04520bcc2a50462038a0b4c5210a760de40b4823101c905a610b85528137099c142846681330254042848109be140404c809b09921a14758837901c9026e0428095013201a40dd852109be140404d82e108a61174296888d1cc212042e882e300f21da473982bc813310a44968b190a960acc15880e10885025624085d1010a117444684df06fe1a1403482e300f21d9c1988434810b01a40dd8085091e065c240878f04de05a4144845f05921484130845309be0a1c04c85d11ce61b6422e8179190e079406d82c1012907962298391054e12040348c8703ca10c4404888d099e1574450839901c20db438d866f0306091a0f2c3911dee079445088f70ed105e6144828708a601a424081bb0f1e09bc22e83910a42137c22f85d11ce60b34152829502f10a9e1b184c082f30ed477b81e502f10a56290828909be1204152828708a60214247806903761e3c137816908ba0e4436c85d1032e117c160809501ba079447188a1010600ac47e83a1067d0a260428069091e09841f4855484c312042e88085098a130c2a585011032098424d8ef7012a0acc15880db070d09be47984c704bd0216240806903761e3c042828508d502162408085093d079604e81e4810b09bc40c845308be397c180870d010a0b24144898906a50a2603481bb090209bc40c8ac50e1a117422985d1072221ec3c782f7086a0274422426f8986154417b85530e1a021403484810ba2382c0ca82a9049e1722041c7790c5e020a123c7e10fd21f6413282cb0fc9079643d88448377022c14484910cd106363fd87f3052a1fd2082c3ad115101ce039817a81ff04f4471408381fe280421987d9050e0a140f289131ce61a0c4a6407d8776014a03bc41d0376059c22b887100fa14f403b81bb0b2a0bc402384f90106041424e83ed01260b72082c4f9093a144c1f680930ef9020e29e8047060e1c5203ec077037614f4023841d08ae22143fb816710e216343d185fb03da162c0c6831b121901de0dd84a50cd610640418e4309ba09bc2908247093a0a9c4388583069610740b3805300ee179403e40778a7a011c739807707ae11f41bd810484df091c13782b48833091c0ff808100f61064137c6df09f209bc739853d08ae12943358901008e06ec438841d02ce014c1838e4f08b612a42fc848b0bae1a7c06e8bc1020a1dd2254c743145620f437d87de894b13e42d841e180a6144c1594083810609840f0448b883a059c36d87a28523144c00341bb8a7a122c27c816d0906011c183841d09ba06ec1df83e504d2115c1e886110e2a1d341b884788377214429e848b08f6120c02383bf035e115c148849f090e129442e88c705ae06ea252c53d008e1f443ef8409108e0f443e1448b8a7a011c23fc35505a511f61aa877a88f31a7c07d407d8a7a011c183841d05ca115c38a81bd000d0136289802a808f2334026807d008e118c465407d88be24744dd404d809a01f4462887b08a6231c273863680fb21cc28f847b0af23bba026c07d009a3b4c023882100d211fc2a389b4809b117c36e828b0b3e38ac23c8f3b009a288a23cc28b0b3e3b4c46387f7046e02942c788a680fb11f423c86dd04d21404145878908b2077c031807c88fb011c0348479800a1b72211c1ab036234fa1f8c3f1084511c651a87e302e22462234c8e3122e0cfc1ed813d922604f43ec445b93fa243c09e87d0889f01a4571444b88ee0b6c5488f1280cf1da40338800886b086c3b488cb10fa1a64400442d9376274c3fc89c4884301a41eb441f813a143a208c4d908210e8e1df8052852b13a41cf40a5852a029420f876b125602942a1847d0a0e042c79740a5814a11f440b40a585a6107c1d1876105a610741d6804708fa1b040528c96883f03fc07843ff890606520bcc1790ee60d543c343f78e1e0c3c37543f1964a075a1d8c27b0ac10e6e12485c886db1f1c18b8744868b1edc3a8813b0fc90c76113871685a31be407e41038816040a156cab7157214ea0a4c0f7029109fe54a845b155907860d18e30828f35641848d56822710b41d840cf819e22e2029c24700a503ee0eb8035028d014e029845d01f622e43d08e3f10b637f446081130fea0b4410d411384da07ec241821b09120ada07dc46302261e7407d83550651044e089851908c6117402989211c7e03ec19483df03c2059c1cd827f08160c741d082ad02e21fb4339847d103d0c7608187f0855b360c69a8a9b175a235a13fc861113605c417983a11afe2a6c6c141e187be09b40fd84830436184c390889a8227118c22e8053124237f471f88a310d2237c179817103c20ab440140539242044c029858f1159044e490811308ba2362089c9210226)))) (q (q (ReplayFast.packedGroup 6 0x4143ce85ff016a04043338856820b03fc22e889b09b23b4c77c40b5820213b408180ff08ba226c3ca840b020a086c23a86cd016a17640c782c2820b0c7c08040b5816a1762080c1011145040e07f845d1da6226c3ce81030fe1040648e80ff81fe005444d40ff9142107c311841d09ae3b4c08085ee809b01346bf40d79152011c4f983550729011e76980d7002a107c311809b09ae041404d804700ce044416983a901fd0446275804700ce22a4440809d0239041667c878c81ff13ac1698765023a222204dc6dd002a026a063c3ab0209029629385ee81370294138861109d6011c0028483051e019c063835f0102026c0ca827503d60b4c26b841f0c4618b42d9887b01fe02740ce8137110103fe2f7829f08ee263206bc2a3083d031e05282710c22011c002828f00ce148459480c700a21b1c253814b06ce05ac1fe8650818f120c138882b0329029626b8047083e188c07e80190c121a540528526816f38ac365404781e21b7420f8623008e0a3c033816d00d20f4c290827106be07c43088051011a19fc03686e6808f011c034809d1c56135c2f784af05b63cea023c06909ae17cc29e86b50bde147425689e50cba011a033c0d709f2140436e84ff11c6031c050807913d202dc5db84e3098e219c36888dd1196086c07f811100ce09b44bc81fb090e0adc3d6406786662004033838f089621f407784448223086c46e88bf108e195c45040ff8ce215341f3849881af13e428086dd09fe238c06380a100f202dc45f88dd11961db410d88470666228406b80630cee019c31240d791c6120c124802f0571031e0348078816f13e449788b080f324bc03c40a18816103c5244079814213e445884f9117e0b4c27f88e300f202dc46e40b991c602de2058048814313e408540038552000a04dc55506a2154a04cc66d0bdd0216491849e81070dc424f401588a6117444688e300d2005422e888d00f3117c6b2405782e610e2017c7ad02e2219a005c979001610bc088802f0272114c2428173066d002e22f8713090a07ec017805703c604e413685a500d2137c0b0800b01c2036c34f81110536058c29d81c707ad002e22f871300f200bc02b8453027201a476c818b01b20f2c3c8800b0cca110203dc69f022101e6017845d08a6117c2438895111a0d0a02bc02f03f609b4242811903a6114c09c81730c8500be1e58285005e121429080790bca03c2017c4850a4201e42f2845303f601a426f80c708be11741e5805707220c840dd82d304da238c24f84871db200bc4c4808501060e84123807b085e0e2c1bc83f680f7114c24281fb093e3b6403482d309be031c0b081a501721a7c1f0841680f301ec03481bb0b4a07ec242869d093e117c24781bf028601e40fc407b89be108406340798dfe2ca442940738daa017202bc5ed0031007e12480fe80331174039805d0a42140426f801f003210ac2b184d4803301a43358501003e01a4147805d08be266c229805700f2120404d8081003101e600e8c7d02f608e42ca82f480af117c02b800d0f05015e22f869f0a0201e402b806900ba266c240809b012601ec215878b111a1d24450407b890201ec00f850100ba148426f84d50ac610c203dc45f003e140402e852109be00dc57d401f88be140429084df09a6134400f892d0caa0264247849b00f61b3c00c401f80d214042688481003e026c04080a10936055a050c45f0a0201a422988fb014210bc0c5879d09be134c240805d13361344290828f029e007c04d8081096e08941f48d0c81431204034805d08be266c26984d10a42137c2298501051e053c00f809b0102223400c8a0303fe1c3a00fc05d001a007c63e881a81370a3c04681950bee0bc204cc3350dd2206203cc0691e0901ce034805d08be0f0a00cc07f00ba117c034845d13360f0c229822f111a05ec0cf8da11406006401882bb0f1620dc4278831104e146c47840199b42266c1e1870f0dca126c1248ed30aa608a446a80e501620d544d180191129017622f816908ba026c03c848100d2114c3e2879300ba0a9c0398627093e051424384910f1e045404c818b00620cd4705855504ea0e6c050815b01b6395c43d89070f0215fc05b8da114061dc45238758816f21ec04e88968143062c01885c8813331f404c803101c208ec1cd4099800e03641b440738902114c03c87c50f260174153816908ba01a444684311012238c2678d1b00e6127c04c84870109026624f898b013200c406b80e10aca0e6a04cc36d0cde1c6c4208183068901ce2678d1b07020e1429c80a100be02da02ec0790902114c3e2845d02d2026c03482e305be14b444688e300ba026409e8031161a01cc24f8e0b096a121c08a831d0aa904f622984810f8a14b444680691142238c40082d3117e0bcc1d0890480e7223445088bf05e61bac3d6405d91c614b400e80610036017403d87090d1e1a94392807316220bcc18681a88133148404d84df08520dcc26a845d00d20e64229852d111a238c16f82e300f21e4c24087c502d2082c1e4839104920d8402b802b027a02641238487022a05c436d82f3100e00c46c6842318e105a604d807900d2126c178815787d2154208ac8951da6198c0da808511c5026e03c8793090213fc261845f0f8a140427c82490dba1314034809909fe13e44718501090e152425a8085027a) (q (ReplayFast.packedGroup 6 0x2332027c45d118900a626c847b082237d40ae84270ad212cc10e400385b60f32000c071000600041968029010a000406a883a8053000c43287408007000400185330a5e013c3718028809f1cc4000402980021a7c000808501b6038405a80290a6214cc26e84e1024201640278091160a2a5c59b8107105e1ce2048c02909be137433b404f80062ac455a81b1009d016626e8800805302441a884e1008e000c2998059025e00a41f740598122027c05880b701720214000805901aa0d4425c84bf06de08fc0f3808c8173000402c808501aa0384001853309ba23243a780bc816f02d405b80850002000c26f84dd01c22d94232869f0e6210cc2248aa7166e05d45a740b7874a1ce204fc085000214c4270809f016a038406d8abf0812031a04fc0b7010a027c55f809107b2138402384870a621ccc2048674816f0cb4000409f81b60002048c091010a027c0708000813f2a2c1694091810a000429880e108050216042809100020cac5b6832d16ee14c429984e10a5e2c2c1fd88a906d6027c15640918122248c5b74091816a20cc1848b6c810b0004298871d065a02145b7844715361012042c0010e3a0cb405a84df09c20c2435b8b6c80a30c5405a40018a620004001852f093e0d4402881ef07d101c6001852f093d0146028807114fa02d4419830914f101460288071800614bc0424051816a0c5c05a84df09c20b940284001800201c40488307108602dc56e8adb064e2b4c14e85770b5639dc56140b79086024418380b7064e03645b68b7916160d1c14e40b790860244183807116ee03445458abf06ae3aac48f409180e2000c297849f0a6213742708923012203e45424091816a14c426e84e101f21d2a028cb87062229e2024c44708c9000603880030a5e127c243805102b2000402484dd09be283450a862f0e79012626f88b909c201242728757021e2772024c47b09c2011c33d89e08003000c297849f09be014425380750b7201c424384dd09c204cc5438b6717222d440c38001012210dc05b80490f99024626f84e1008e13a46ea86230be61ccc3e787550fcd01d61a781ca80a301c4001852f093e121c26f853309ba138403a809100a211240ef80e9039e02e433b804704a2064c1c98b61031229f205ccb3907262cca048c0c309ba138404880b701be02e43e640df800614bc24f84870186024405b84e1008e12846ea86290c06037c3e487cf0816064c1c9843c81bf138402380c3012212841cf80b789be1e9a048c0030a5e127c24384df091a116422480b50f4e137427080910f9a211c3f44091897212fc27086dd047e09d430c87cf075e1faa03ac0030a5e127c26f84dd09c201d42468459089202d402887d50fb21f043eb87db05b21394388407589ba01c426f84e100ea1f543ec87c1008e12840874075800614bc299805103be073c03a8133167101d626f80ce80e314c41cc84010e81017e1fa82d280a3014402f8a67030e2c8a02fc18906b101460018a71164e061459e40298a6612fc3e980030da6137477480f100bd000e24d800309be137423280710052000c26f84bb09721374270805102ce01d4228809114ce19dc40e8a8514ea036452e812514c5024626f816700061374049880f0d3e016c00982fd02560bc4275867680eb000c02881db089a01d404981f5040213ac120811480eb137c0388003016a138453e83090e4d01c6001802909be1374270805102ce01c4172812b031a19da014c4df034e059c01481a7000602d429884df0a661374270807516321a7c550804b062a03c44098aa680eb069c01480750006137c26e849b08ca12ec25c8a5b14ce19dc048845103b613ac2c440918006297c3188a81067a29e203ac003016a137c2708071062e20d2038c00309be137424d84650122000c05a84df097612e429984e106220c5c18d80750d161144038803d03b60bac2c4802516de0aa43dc877e80eb024400184dd09c214bc3188b8b00ea093c1e180130c6500a601481a7000614c426f84dd09c210244cd8a59166e06cc73a86768053137c0d3806509c202dc08a8029165502de00184dd09c214c426f853301be048417280f10cee012c59840298366011c2848250800700a407f853103de000c02884eb026d000e028849b097202dc00185530e82040a07fc02900a203fc26f802900a2059c24d853103de0cb419284b909ba0aa406a8553023609443a0867709b62c6a07fc4eb022902de1208886805314c40f7802909ba137c0288167022203fc3a08677020202da07fcb05165608b407f402989ba137c2708139020a011c08580510402162433b8093160a299c54b813700522cdc1fd8aea8217137c0288166820b014409c84dd060e07ac26f81670222080404988651e3a041413a810b0e821b5c0ce867682172c140948b38820b138410a84df02ce137425c84bf140a07cc085810482730c1c29884df097212fc0ee805102ce044410a8a05046607bc0f98741020904de26f84dd02ce19dc08a8b0501b203fa082cb4f020a2cda08ac4df09ba059c126411189ba092426f84e102ce2cac33b86d704b2011c1e7825104f62daa082c13f030a2bbc584410389be059c5bb8b370552096412882811705040607e80f081ff049456340b581fe115c44e80ff08ba086c05a84770202122408184ed0f2a230c2ec40b58436) (ReplayFast.packedGroup 6 0x9d46fa80e8805f00bc015404b85ae1c8a016c21b0a3600b405a8015002e027420682d702b901264408da3014500e620684750a3618fa016c015033609a4241804b007207040b5803f005900e6025805504d2120c0eb806d007209a400a80170092086a025c45903be048c00a8cbd002e01840c7805504d2002c241807b00fa127c02581a302b2023c031407b843611d409788ec80c7086c00b8475197a146c13a828b049202c401586db0266368c052405584d2013c28e8069002e148c362821b0272103408e815c809302fc024404b8436120c00a8017038a127a024c48308b2048c39080b88077120c310403984e2193c1ff400b8796002c01c809f00960124031848304da07ec24f81e900aa01ec08c81d3007611940b586c7091a05242c2407b83f6120c24f84870016005c0c786870435012601c807b013e002c0fd848305ca0f0c024407b84da002c241804700f5012624f80490109027e292826d013e1b1401c83cb03f639ec34f8516813f00e40fd800b09060f2c24f81e908ca123422380fb013e0a6207dc66504da11e405a80bf082e0de41bf85c30d6500e601c821a811f023c07d403992f207ec02a83cb04ea002c00b848708b2048c20682410072242c36f80e501b2081c054403988b20f2c0fd80550482002c00b848704da120c09184150bfe169424a848f007200bc21f41458cba02d209fc21b002a32f409f80f0828703c407480b905a6039427783df052504fe02780bf02ed04de027821b026e02e42f385e909de0ccc303864b1c6a3ab4237413d802a027200bc01711b901ce00b80728143005c050402f802e00ba00fc017003d04e600b844e826f005c0b24133802e0cfa097c01705f104ae00b88d48247005c4714121802e19da08ec0170ed9012e00b804a8237005c4f440bf802e02fa08ac0170c3d044600b8848821f005c78a410b802e28ba083c0170da1041600b89de8207005c4a640f1802e22fa074c017111d039600b887c81b3005c43340c9802e22c205cc01711d502de00b88008163005c3b440a9802e1eb2052c0170f6d028e00b8776813b005c571409b8a020a2c2cf82090a421abc00a80ad01b203da04cc3091a9d011e34f895f07e1005e4468047083e188c00b85a109ae0262023c09b05a6057c023409b802a011c04d809d0dba13ac00b86d51112005c280811d0ec9026e04d80f107e603f420f8623002e135c71580a48137006436e4017883e3a9c00b404d860e13e417983a111f60132016c1d3005a045a031c6170b1e018c005809b09d6012a04dc00b00c6163c17280b70ca61a7c3204097873a02d2046c355016901ce2cf85550aa6238c1ec848711dd00c61bb875e80470b5405a400d877e0034231845d01950036231800c80370b5c05a400d801a101c30b808504fe248c0118097076e0392006c0731bfa003427c852100360c9405a869f01b6248c47d8a5f1c62124c22a80b1122a1094155821f014633ac0918d028037102429c83d3080e023404d801b07ce003401888291bfa13e41f680db012602a424f854f0171026e006809b08ba087a04dc07300ea026a054c78101350236231808c8147087c397408d881237f437a83d3001a00c403980b501b61e0422e821f00eb051c18783151aa901ce006845d02cd0036039800d011a129c13f80751e0d023622a84610e2901ce039800d077e0214217809b060e24a2042c18b065e02d2039c00d077e13e4290803508120f4407086c280d7201418783151af1003603581fd00d613e41df845d08ae118c0b68371101623ec05a800d00b6062a035c06b01a6171a035c3bf0b8e14d429c81cf0da601ac04683e7080d01ae1df86d30b8e14d429c81cf07a601fc042806b19460edc01080a9069101ae2e383d307a207441df845700d601cc07240858b36101a039c4071bfa074427c8521019213340d780a3155a01cc05a808501d10236046838d1e310406008800f00260164109836700e1034e29a88228197034c20440979e0e0f9c38a83c7089a2a241be809680e71184029832f0b3a0edc065812c808b01cc0224001800216ea07fc00104a503e6000849681d3000448440e18002052a06fc001058d0366000820c81a300040a740c780021c62061c001038502f600086488173000410c40b7800207c2058c0010d21029e0008598813f00041e2408580022bea03bc001047901c600084d480b30044009841a802f013c26b8016809f0164038804f010901c604f808510ba06bc038887305a6021403b88cd0a32239c3228545116901c60428077119a01c42f088a7014e115c46340a78a3208da04fc7a3010a01dc466809f014e086a04fc8c708ae021204dc463016902160388085119a232c04d892b00e2021446688cb013601cc4624085810a2ebc4654085810a01c429e8045144902164ea88ca80e301c403488c500e2016404280f109b2232c0d783bf00ee217422b88cd118e146413d84f1046e11b41e888a6810b03c4038808508ba11ec462408588f60212048c2d9016902160348a2680fb00041f2407180e21174462807700fa2174466805905a61d8c47088b480fb01c422e88c500ee2334169810908ae118c45388c7116a212c05a405980b22212038c0f11195016602c84eb1195016602983bf08c602d403e8329116a229c22e8457118a231c03b82d90dde))) (q (q (ReplayFast.packedGroup 6 0x9146fe8715018e001c086869f01ba1caa01cc0490032117400680390212035a01cc04d0092006401c81090fe500e601c803f03da1c1c10d404d80920064084879e807f012400c804d007e0424437404d8032118c05a845d003e00b436a8005128a251c35c804e8093006423180b500920e9c78d804e809300341694005801a001200cc0490062013400c8111022a0124018804d003200b4091805d802e102c090881e809b007c36a80c90092045400a8017005a08dc0914049803e003413585e100ce00fc24180150006005c085855304360274243849b04fa2edc30e4039807203a400f800d001603f406280308073007c01c80490d3a090c01840498072007c02786d508c602d4006888100920d7416986c904350126231845d016a00341aa89868073118c22e801f005a0034017828f007e104c024804d0dae059c0d0855911123a342f885fb0bfa164c43587ef0436064417380871a7606dc0f5822700ca169c38a843b00710136017841308ba2224017803f082611742ac86a3090e012436b8e8d0be217f443581c90fdd0126016888a807f007c00680fc805f007c00680fd0061007e01f8073016a01240188061005e00b4006812308ca092402e8067051a05fc00f88fb0786266c141403f80ea01cc05a803f009200b4006845d12020b4c43088d902e2013445c407580e602d416b87a880e701240178061005a117c231811102ce048c00b81210492102c596881e807f00fc05a8463015101860248031005e0a1426480610dbe126c2a984c7115e07da030c049026a00c2024c02f005a006403980750936012414381e108c90126024852100ea03e4039802f003200b4139846504120a2c039802f00320a3c280802d0a42018428986f7029a02b4068407584360034016802f003201cc351828b0e1a02d403a8e2b04ea01f428d80830dae087c03c820509460a843fd8877095616ba041c167016a1404084824505ca23ec04c8d4c80fb146c006802f00321a8c3868e2b04ea136467080798e761b5c6d1821e80eb048c00b81150f5501ce017801900e501260178019009201ce231804b8436012c00b4049805a00bc00c804908c901862808e4108c90126006810907ad00be0168049098e140427c80310006048c00586ab030200ba024c049006201f4006806107ad01ae172805480c30124018800d04be0034024803100e6118c05a802d0e2a0a340bf807d002a148403c81fd00c201d402a81d100b60eec019806b05560d5428240758b860abc1bf86e9019a01d203cc00d09060124018826900e6118c05a802d0e2a01f400a852108f2256402a807b00f209542ab4079855e0dfc1ba807708360e0a03ac12d0a2901ce2418049006209a400a802d001a000c23285530aaa126c03a8e0b031e1982024c01500f2005c10d802d024601cc167804880e711d428d872880930034027821b002a01e400b8475197a00b428d85ed014a1194041808507320ee408d80730ea609d40244083813601e40168123002a005c10d800d0a42120c2328ce10162041c0ac804f01421a3406f832300260b1417d815301061eec2438539011e05bc079838102090296408821b009e074419985c901aa17040928b2e80f300540168463016a23ec08482451bfa0b9440880788147345c2898d28811f21d43fc810280f7118c3814075890e00b42318123043632f4050809d0d99018607b80ad0156023a025c12119c100c602584f9001a0184290802d08ba00c4080891108c602d438a805b00aa148405140318096047c025800d12b2012c03d8061124a118c22e80a506ca0d8c0668e5700ea1ba4018812c80eb00b4231871508ba2e1405a808503a2036c19a805b11ee0e2403a80110a6a14e40cc821e814b012c03d802d08c61c54052838501b60212052c04b09f20184492846308ba148437485c3019a03fc09640618096014c1dd80608147029c1754061809613e403080a31022117402985130d3e0b942e440a38096117403082e5016a00b402985130779023e710807080f70eec0254079837a0a42031c0b500b60152030c46300950156148818a80970054025402f849200ba025c02d0246005c65e847b0096048400580a901b20394074851f0a7d012e00b847b005a048c20586ad01c900fe006847e807334fc62e81ab1a9100b622b800d02561164046400d809e003410d802d00ce00e42a883d900d2005c2b380c880730034027821b005a019c199811b00e601a400b8487091a153c19c81230c1617d43ff8b1f016900b6006821b00d2005c1d9804b0169000e005848304d200b4001821b002a00fc14586d50072073c0ea87bb03a21a04007822a8073148c36a801702b2015426984c7042200e416782d7016a0ee4061838480ab09a4031403f80aa04fa001c21b002a146c04e800b04d2120c0168003039e07ac0304003805a015413a800b02b2000c14580790436005404e851b011e09a4291800b01460334070816b049200fc01a80e2800701ec48a800280f7002c13a805502b2086c00a810f013a023c016826300f601bc35e40a3842203d2047c017176e18d4024407b802a083c0b540038436005400b840d013a01540ac802d04d2383407780bf026e013c05f8003020901865db806080c70d047064049809222a2016c015013a002c00a8cbd005a07ac10d851b00c3) (ReplayFast.packedGroup 6 0x619a8c7d1cbe189c01a8001004d003e6a9803b00a2353c7308d4c8013005c01b8019001e004c049880f00760144004400f802a0044034800f0015004619a8035000205aa007c483093e101c1a8869f06760732001c017001e000c02180590025003e01b800300a200ec0038093101e002602d87bd1b49000e00180590085000e03488e500d21ebc007801d011601fc03487af002a005c004804300ba05f434487030022016c0018140803b00740bf801f80ba010a00ec0690f5e003e015817100d2010c02e88688017003c00e803b00a236940058008803b005401982e4803300dc003400f806e01a400b804300ba004c00789231b5e001c01f8da91622019c68c81271b3d004e00b80070126203c02d8da9002600fc47c400f802e005424f84830226354c046873a801b0f8c0274007801a001c07580611b5d0036006805100323002006cda9005e301a005c03b1b4a0d3402f8daa800f00ec01c8c068007000c601802d1b49000e00f80311801000601280810006001400a803705fe003c033800701aa00043498071024e01ca000c003000e036c000800b0711001e00a8043098a001c00087030701001e00180370102008400780cd01ce0014033802505fe005434980070042000c0128011003a0f2400680c100d6019c168400d801a102429c86f500c901ce0398131196501ce01d81311961001e003807180e236f401f8dba80e3014401d8db880d7036c034400f80ba018c0214003802a0204012803705fe000c0658084800700dc040800507de009417f800f00060fe4169400380d6006401c8002801f003c60a803b182d003e00c80391b9d000e05180028017002c0014007801e001a035c06b000501be007882c80db003c36b40699bfa000a033c00f09610196007858080c70914001405d89fa000a02cc4fb0005015e007888080ab003c4454053801e1e6a026c00f1111011e0078890808b003c42a40438a2a000a020c3c1000500f61df80028067005c2c78048803713b427788ba801f000c231800307460122004c00308ae0c0a000c00308c6000c29c8535003611740008515098a002401982e906fe129c1c580ec8003000c22e803d00360f54288800f006624a4000400f8006115c29584d3017a000c1ba804f07a200141f5810907aa014c00788831182216c0aa8760801f0f6c0078d27007e373a01ec3d105a5006e00d8003007a013c1e8800507d60f5402981090a6a115c22e87c502ce01040318d5b00763572020c3dd008900f6001804f07a200141f581090a6a115c22e86d908e2059c39d88f51a6d006e002847b000610741ea80530212013c28e83d100c6006c213403788ae000a000c00308ae001429a803300ae000c08480090066115c29a85390f76077c1e8800507d611741bf852b00a61444231838b01d60ba4000807704aa096c04a80648067005c7418048802f118c00140098006118c0018013002e0e14019800908ae0c0200bc0030086185401e80d3006e0f441ea837f002e145429a853903aa07640298109008204b2022c51d00ce0f6c0258a0e8083000c00283eb00a60a5c758805900c9005e001851101d9002602080848007000c034804908be000e022804f01e20024026809d0006005c26c865b01c9002600480b7002e136404e804500061464023404b88f60172001c0e900aa000c04f804a80ab114c02a405d80361ca202ac0150006027c00281230222043c001809f00b9000e00280b90a32000c5db813d0c7203242eb80f105a63aa41ad801708be0152001c0c9000a000a023c0b10c3a0c14023406b8e0a00ec5eb406791760f8c32f4065800a1dac169875d07621d6a031c6d70e76094412c823504ed018600c8c0280b302cc00c87008007000c05b8069002e086c2ed804e80ab032409e899b0045013602680170012088c1cc8424809b002407e40238046398a024c08d05a5011e0dc80a8808b001405c403f861202d201dc30f016900e618880b480630c4c05a402f862e02d2016c3190169007e18580b480330c6c05a400f874202d2005c45d00f50026002800380060394027813d0172002c0048cbd01d209e44c280f08013000c0348009176e04f40058142801301a400582d301ca02e40748045016204ec11080f08007086c28d8015002e32f423a840d0c3a181c001818f05de013a001c005001632f428d801708ea186c20680e90172000c134825d0406082406c84f104f618340278005017209a42918ba106ba0b4c36280c8800f02d431e8089102a00240a84005800a001c00c845d1c55001600c8463016a117400f802d0daa0b9438a8055003200bc0408463003e016c05d800f000a1942007c019000e11cc00f827108c600bc040805b001e1b5400983670d3e117402381d51c86148427c802d0062095402c8070805f0064290801f1ce209c4003847308c6117401780470d3e11e40ea849b03fa0e34718402f805a00642318715003e1b5422e806b0169001e00380390062007c0178019001a117423185e105ca00b4037806d0e2a018a01cc01f001a001c01885e10032117427c802d0a4202bc01c80130176016408b836712b2095c0384039803e001c018826b00321174017800d0bc2118c172802d016a00ec0fe805b0e2a0152003c28f0032118c05a84f908ba007c0168521007e092c01c86d505ca)) (q (ReplayFast.packedGroup 3 0x400b88b301221ea2000c0010066107400180090a32005c01b800b04f632bc27886470c020e5c45680910051002e4318519009500260028047002a002401b8054801300cc026805300ae0c7c0008045072e17fc2f98754800f0d6c04b8022800700dc18f88d9000611ec26c84f10a32001c13d856b02520afa003c31f00a9000e18f803710c500060318001000601040244003807a000601b8015002e001c00580090002003c006801f000601a412c806d04f615bc30282e51b3a36a4037803b06063692006c0170012001c000800f003e000c00d801504b201b4067827b001a38d479086450ff61ff42f9840b0289) (ReplayFast.packedGroup 1 0x198005002a005c000879f0f4e1ebc28c87a1012e15ea000c0170066000400a80051156237c28c88b90cda001a000c033000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24518 : (runProg 6 (evenMask 217) (s24518,get4 s24518 0) p24518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h15 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24518 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5206 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1229 u84 84),(R (R Z5794 u107 107) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6840 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3787⟩,⟨⟨(R u71 Z322 71),(R (R Z5342 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u15 Z1572 15),Z6006,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7055,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4144 u84 84)⟩,⟨⟨Z653,Z5438,Z653,Z653⟩,⟨(R Z1815 u107 107),Z6284,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z3057 121),(R Z7400 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4488⟩,⟨⟨Z969,(R (R Z5621 u107 107) u117 117),Z969,Z969⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,⟨Z3458,Z7615,Z3458,Z3458⟩,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5250 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1365 u28 28),(R Z5822 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2582 u52 52),Z6888,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3858⟩,⟨⟨(R u65 Z418 65),(R (R Z5361 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6070,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2933 57),(R Z7097 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4236⟩,⟨⟨(R Z704 u80 80),Z5498,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u116 Z1847 116),(R Z6348 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R Z1073 u117 117),(R Z5668 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2247,Z6715,Z2247,Z2247⟩,⟨Z3589,(R Z7738 u28 28),Z3589,Z3589⟩,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5291 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1426 76),(R Z5848 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2637 u52 52),Z6924,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3880⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2954 121),Z7224,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5530,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1931 38),(R Z6410 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3232 u64 64),Z7506,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4692⟩,⟨⟨Z1108,Z5688,Z1108,Z1108⟩,⟨(R u76 Z2288 76),Z6753,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3656,Z7793,Z3656,Z3656⟩,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5321 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1497,Z5968,Z1497,Z1497⟩,⟨(R u116 Z2706 116),Z6955,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1752,Z6230,Z1752,Z1752⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7303 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4356 u117 117)⟩,⟨⟨Z897,Z5580,Z897,Z897⟩,⟨(R u57 Z2099 57),Z6506,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z7572,Z3321,Z3321⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z5760 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u15 Z2408 15),Z6798,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3733,(R (R Z5170 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5223,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1274 121),(R Z5802 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6852,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3803⟩,⟨⟨(R u71 Z329 71),(R (R Z5346 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1588,Z6020,Z1588,Z1588⟩,⟨Z2836,Z7060,Z2836,Z2836⟩,(R Z4168 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5453,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1819 40),(R Z6304 u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7413 u28 28) u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4508⟩,⟨⟨Z982,(R Z5634 u117 117),Z982,Z982⟩,⟨Z2188,Z6606,Z2188,Z2188⟩,⟨Z3512,(R Z7645 u28 28),Z3512,Z3512⟩,Z5041⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5268 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1373,(R Z5827 u109 109),Z1373,Z1373⟩,⟨(R u116 Z2589 116),Z6894,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3862⟩,⟨⟨(R u65 Z427 65),(R (R Z5375 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,Z6090,Z1637,Z1637⟩,⟨(R u57 Z2940 57),(R Z7173 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5509,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1859,Z6360,Z1859,Z1859⟩,⟨(R u126 Z3197 126),(R Z7470 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4624 u109 109)⟩,⟨⟨Z1077,(R Z5673 u107 107),Z1077,Z1077⟩,⟨Z2254,Z6720,Z2254,Z2254⟩,⟨Z3596,(R Z7744 u28 28),Z3596,Z3596⟩,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5858 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2646 116),(R Z6933 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3884⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2958 121),Z7265,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5549,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3254,Z7515,Z3254,Z3254⟩,(R Z4720 u117 117)⟩,⟨⟨Z1119,Z5693,Z1119,Z1119⟩,⟨(R Z2316 u46 46),Z6767,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3689,Z7814,Z3689,Z3689⟩,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5326 u26 26) u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u126 Z1535 126),Z5976,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2735,Z6976,Z2735,Z2735⟩,Z4104⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1761 u102 102),Z6238,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3021 57),(R Z7310 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4408 u117 117)⟩,⟨⟨(R Z913 u84 84),Z5591,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z5766 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z6809,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,Z3739,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5231 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R Z5809 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2522 57),Z6863,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3823⟩,⟨⟨(R u71 Z363 71),(R (R Z5351 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1600 u79 79),Z6040,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u120 Z2860 120),(R Z7069 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4186 u84 84)⟩,⟨⟨Z687,(R Z5476 u107 107),Z687,Z687⟩,⟨(R u40 Z1825 40),(R Z6316 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z3106 116),(R Z7427 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4562⟩,⟨⟨Z1032,(R Z5643 u117 117),Z1032,Z1032⟩,⟨Z2204,Z6642,Z2204,Z2204⟩,⟨Z3531,(R Z7693 u28 28),Z3531,Z3531⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5275,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1379,(R (R Z5834 u109 109) u117 117),Z1379,Z1379⟩,⟨Z2611,Z6910,Z2611,Z2611⟩,Z3868⟩,⟨⟨Z440,(R (R Z5380 u26 26) u90 90),Z440,Z440⟩,⟨(R (R Z1656 u80 80) u128 128),Z6114,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2945 57),(R Z7195 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5516,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1871,Z6370,Z1871,Z1871⟩,⟨(R u126 Z3205 126),(R Z7491 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4646 u109 109)⟩,⟨⟨Z1088,(R Z5678 u107 107),Z1088,Z1088⟩,⟨(R Z2267 u12 12),(R Z6733 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3616,(R Z7751 u28 28),Z3616,Z3616⟩,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5309 u117 117),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1469 u30 30),(R Z5865 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2665,(R Z6938 u80 80),Z2665,Z2665⟩,Z4056⟩,⟨⟨(R u76 Z575 76),(R (R Z5398 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u38 Z1713 38),Z6200,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2962 121),Z7287,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5564 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z6438,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3258 u128 128),(R Z7525 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4919 u84 84)⟩,⟨⟨Z1125,Z5700,Z1125,Z1125⟩,⟨(R u126 Z2386 126),(R Z6782 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3708,Z7829,Z3708,Z3708⟩,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5331 u26 26) u90 90) u107 107),Z294,Z294⟩,⟨(R u126 Z1546 126),Z5986,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2745,(R Z6994 u28 28),Z2745,Z2745⟩,Z4120⟩,⟨⟨Z609,(R Z5422 u107 107),Z609,Z609⟩,⟨Z1765,(R Z6254 u28 28),Z1765,Z1765⟩,⟨(R u57 Z3031 57),Z7326,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4450⟩,⟨⟨Z926,Z5596,Z926,Z926⟩,⟨(R Z2161 u46 46),(R Z6544 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,(R Z7593 u28 28),Z3353,Z3353⟩,Z4989⟩,⟨⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R Z5775 u117 117),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z6815,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,Z3775,(R (R Z5196 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5242,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1358,(R Z5817 u109 109),Z1358,Z1358⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3837⟩,⟨⟨(R u1 Z389 1),(R (R Z5356 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1605 u79 79),Z6050,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u120 Z2908 120),(R Z7074 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4200⟩,⟨⟨(R Z700 u80 80),Z5488,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1833,(R Z6328 u80 80),Z1833,Z1833⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7449 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4594 u107 107)⟩,⟨⟨Z1051,(R Z5664 u109 109),Z1051,Z1051⟩,⟨Z2242,Z6690,Z2242,Z2242⟩,⟨Z3572,Z7719,Z3572,Z3572⟩,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5286 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨Z2630,Z6920,Z2630,Z2630⟩,Z3876⟩,⟨⟨Z473,(R (R (R Z5384 u26 26) u90 90) u107 107),Z473,Z473⟩,⟨(R u1 Z1672 1),(R Z6132 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2949 121),(R Z7205 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R u15 Z768 15),(R Z5524 u109 109),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6390,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3209 126),Z7501,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4666⟩,⟨⟨(R Z1102 u30 30),(R (R Z5683 u109 109) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u76 Z2283 76),(R Z6749 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5317 u26 26) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1487,Z5939,Z1487,Z1487⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6947,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z4076⟩,⟨⟨(R u76 Z582 76),(R (R Z5403 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1726,Z6212,Z1726,Z1726⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7297 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4334 u107 107)⟩,⟨⟨Z864,Z5571,Z864,Z864⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨Z3263,Z7548,Z3263,Z3263⟩,Z4935⟩,⟨⟨(R u71 Z1158 71),(R (R Z5753 u107 107) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2401,(R Z6789 u80 80),Z2401,Z2401⟩,Z3716,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5335 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1557,Z5998,Z1557,Z1557⟩,⟨(R u62 Z2781 62),Z7018,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4130 u84 84)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5431,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6262,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z3045 121),(R Z7359 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R Z964 u84 84),(R Z5613 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2173,(R Z6558 u28 28),Z2173,Z2173⟩,⟨Z3375,Z7605,Z3375,Z3375⟩,(R Z5027 u107 107)⟩,⟨⟨Z1222,Z5788,Z1222,Z1222⟩,⟨(R u40 Z2463 40),(R Z6829 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3782,(R (R Z5201 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5207 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,(R Z5796 u107 107),Z1235,Z1235⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6841 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3789⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1580,Z6008,Z1580,Z1580⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7056,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z654,(R Z5439 u117 117),Z654,Z654⟩,⟨(R Z1816 u107 107),Z6292,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3059 121),(R Z7403 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4492⟩,⟨⟨Z971,(R Z5624 u107 107),Z971,Z971⟩,⟨Z2185,Z6586,Z2185,Z2185⟩,⟨Z3489,Z7627,Z3489,Z3489⟩,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1366 u28 28),(R Z5823 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2584 u52 52),Z6889,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3859⟩,⟨⟨(R u65 Z421 65),(R (R Z5362 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6074,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2937 57),Z7100,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5501,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u116 Z1852 116),Z6350,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7462 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4614 u107 107)⟩,⟨⟨(R Z1074 u117 117),Z5670,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2248,(R Z6716 u80 80),Z2248,Z2248⟩,⟨Z3591,(R Z7740 u28 28),Z3591,Z3591⟩,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,(R Z5849 u117 117),Z1427,Z1427⟩,⟨(R Z2638 u52 52),Z6925,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3881⟩,⟨⟨Z493,(R (R (R Z5390 u26 26) u90 90) u109 109),Z493,Z493⟩,⟨(R u65 Z1698 65),(R Z6174 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2955 121),Z7231,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),Z5531,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6411 u28 28),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4696 u117 117)⟩,⟨⟨Z1114,(R Z5689 u117 117),Z1114,Z1114⟩,⟨(R Z2289 u107 107),Z6756,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3663,Z7799,Z3663,Z3663⟩,(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5322 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1498,(R Z5970 u80 80),Z1498,Z1498⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6959,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4092 u109 109)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5410 u26 26) u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1758,Z6232,Z1758,Z1758⟩,⟨Z3018,(R Z7304 u80 80),Z3018,Z3018⟩,Z4366⟩,⟨⟨Z909,(R Z5582 u117 117),Z909,Z909⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨(R u71 Z1171 71),(R Z5761 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2413,Z6799,Z2413,Z2413⟩,Z3735,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5227 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1276 121),(R (R Z5803 u107 107) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R u71 Z332 71),(R (R Z5347 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1592,Z6032,Z1592,Z1592⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),Z7061,(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,(R Z4170 u84 84)⟩,⟨⟨Z683,Z5468,Z683,Z683⟩,⟨Z1820,(R (R Z6310 u28 28) u80 80),Z1820,Z1820⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7415 u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4510⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5636,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨Z3515,(R Z7646 u28 28),Z3515,Z3515⟩,Z5042⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5269 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1374,(R (R Z5828 u109 109) u117 117),Z1374,Z1374⟩,⟨(R u116 Z2590 116),Z6897,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3863⟩,⟨⟨(R u65 Z430 65),(R (R Z5376 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1643,Z6106,Z1643,Z1643⟩,⟨(R u57 Z2941 57),(R Z7178 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5511,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u116 Z1860 116),(R Z6362 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3198 126),(R Z7471 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z1079,(R Z5674 u107 107),Z1079,Z1079⟩,⟨Z2256,Z6724,Z2256,Z2256⟩,⟨Z3613,(R Z7745 u28 28),Z3613,Z3613⟩,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5301,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1447,(R Z5859 u117 117),Z1447,Z1447⟩,⟨(R u116 Z2647 116),(R Z6934 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3885⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1704 65),Z6188,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2959 121),Z7266,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z847 65),Z5550,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z6424,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3255,Z7518,Z3255,Z3255⟩,Z4730⟩,⟨⟨Z1121,(R Z5694 u117 117),Z1121,Z1121⟩,⟨(R Z2318 u46 46),(R Z6779 u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3691,Z7816,Z3691,Z3691⟩,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨Z285,(R (R Z5327 u26 26) u90 90),Z285,Z285⟩,⟨(R u126 Z1536 126),Z5978,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2740,Z6978,Z2740,Z2740⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5417 u26 26) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1762,Z6244,Z1762,Z1762⟩,⟨(R u57 Z3022 57),Z7312,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4416⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5592,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2151,(R Z6534 u28 28),Z2151,Z2151⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),Z6810,(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,Z3760,(R (R Z5189 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1282 u90 90),(R Z5810 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2535 121),Z6865,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R u71 Z366 71),(R (R Z5353 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1602 u79 79),(R Z6042 u80 80),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2868,(R Z7070 u80 80),Z2868,Z2868⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z695,(R Z5479 u107 107),Z695,Z695⟩,⟨Z1827,(R Z6318 u80 80),Z1827,Z1827⟩,⟨(R u116 Z3117 116),(R Z7430 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4564⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5646,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2207,Z6644,Z2207,Z2207⟩,⟨Z3534,Z7705,Z3534,Z3534⟩,(R Z5053 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5277 u107 107) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1384,(R Z5837 u109 109),Z1384,Z1384⟩,⟨Z2613,Z6911,Z2613,Z2613⟩,Z3873⟩,⟨⟨(R Z462 u12 12),(R (R Z5381 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6118,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2946 57),(R Z7198 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5517 u117 117),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u38 Z1879 38),Z6374,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3206 126),Z7494,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4648 u109 109)⟩,⟨⟨Z1095,(R Z5679 u107 107),Z1095,Z1095⟩,⟨Z2279,Z6740,Z2279,Z2279⟩,⟨Z3619,(R Z7755 u28 28),Z3619,Z3619⟩,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5312,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1470 u30 30),Z5868,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6939 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u38 Z1718 38),Z6202,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2963 121),(R Z7293 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5567,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u104 104),Z6440,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3259 u128 128),(R Z7527 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z5703 u117 117),Z1126,Z1126⟩,⟨(R u126 Z2390 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3710,Z7837,Z3710,Z3710⟩,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R (R Z5332 u26 26) u90 90) u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1547 u90 90),Z5988,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2772,(R Z6995 u28 28),Z2772,Z2772⟩,(R Z4124 u84 84)⟩,⟨⟨(R u15 Z615 15),Z5425,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1773,(R Z6256 u28 28),Z1773,Z1773⟩,⟨(R u57 Z3032 57),Z7332,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4454 u117 117)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5597,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2164,(R Z6546 u28 28),Z2164,Z2164⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩,Z5000⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),Z5777,(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,Z3776,(R (R Z5198 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5243 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1362 u28 28),(R Z5818 u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2556 u117 117),Z6885,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3839⟩,⟨⟨(R u1 Z395 1),(R (R Z5357 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7075 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4224 u109 109)⟩,⟨⟨(R Z701 u80 80),Z5492,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u40 Z1836 40),(R Z6334 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7454 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4596 u107 107)⟩,⟨⟨Z1054,Z5665,Z1054,Z1054⟩,⟨Z2243,Z6706,Z2243,Z2243⟩,⟨Z3574,Z7727,Z3574,Z3574⟩,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5287 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1391,Z5842,Z1391,Z1391⟩,⟨Z2632,Z6921,Z2632,Z2632⟩,Z3877⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2951 121),(R Z7217 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z774,Z5526,Z774,Z774⟩,⟨(R (R Z1923 u109 109) u117 117),Z6404,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7502 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4670⟩,⟨⟨Z1103,(R Z5685 u109 109),Z1103,Z1103⟩,⟨(R u76 Z2284 76),Z6750,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3645,Z7772,Z3645,Z3645⟩,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1490,Z5954,Z1490,Z1490⟩,⟨(R u116 Z2700 116),Z6951,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4082⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u38 Z1729 38),Z6218,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7298 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4336 u107 107)⟩,⟨⟨Z877,(R Z5573 u117 117),Z877,Z877⟩,⟨(R u57 Z2086 57),Z6468,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3317,Z7549,Z3317,Z3317⟩,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u71 Z1161 71),(R Z5754 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,Z3719,(R (R Z5164 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1560,Z6000,Z1560,Z1560⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7031,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4132 u84 84)⟩,⟨⟨(R Z650 u109 109),Z5433,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1792,Z6268,Z1792,Z1792⟩,⟨(R u121 Z3046 121),Z7392,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4480 u107 107)⟩,⟨⟨(R Z966 u84 84),Z5615,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2175,(R Z6560 u28 28),Z2175,Z2175⟩,⟨Z3413,Z7608,Z3413,Z3413⟩,(R Z5029 u109 109)⟩,⟨⟨(R u120 Z1223 120),(R (R Z5790 u107 107) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u40 Z2472 40),Z6831,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3783,(R (R Z5202 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5212,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),(R Z5800 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6842 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3792⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1583,Z6014,Z1583,Z1583⟩,⟨(R u126 Z2816 126),(R Z7058 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z657,Z5448,Z657,Z657⟩,⟨(R Z1817 u107 107),(R Z6294 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3069 u107 107),(R Z7404 u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4494⟩,⟨⟨Z973,(R (R Z5628 u109 109) u117 117),Z973,Z973⟩,⟨Z2186,Z6592,Z2186,Z2186⟩,⟨Z3498,Z7639,Z3498,Z3498⟩,Z5037⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5254 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1368,(R (R Z5824 u109 109) u117 117),Z1368,Z1368⟩,⟨Z2585,(R Z6891 u28 28),Z2585,Z2585⟩,Z3860⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,Z6078,Z1633,Z1633⟩,⟨(R u57 Z2938 57),Z7145,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4248⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5502,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u116 Z1854 116),Z6352,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z3181 62),(R Z7464 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4616 u107 107)⟩,⟨⟨(R Z1075 u117 117),Z5671,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2250,Z6717,Z2250,Z2250⟩,⟨Z3593,(R Z7741 u28 28),Z3593,Z3593⟩,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5294 u117 117),Z87,Z87⟩,⟨(R u76 Z1430 76),Z5852,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2643 116),Z6928,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3882⟩,⟨⟨Z509,(R (R (R Z5391 u26 26) u90 90) u109 109),Z509,Z509⟩,⟨(R u65 Z1700 65),(R Z6176 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6412 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R Z3234 u64 64),Z7511,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4706⟩,⟨⟨Z1116,Z5691,Z1116,Z1116⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3675,Z7800,Z3675,Z3675⟩,(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5323 u26 26) u90 90) u117 117),Z247,Z247⟩,⟨Z1499,(R Z5972 u80 80),Z1499,Z1499⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6961 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4094⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5411 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1759 u102 102),(R Z6234 u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3019 57),Z7308,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4400⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5583 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6518,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z7581,Z3333,Z3333⟩,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u71 Z1172 71),(R Z5762 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u15 Z2417 15),Z6802,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3737,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1277 121),(R Z5805 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z6859,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1594,Z6034,Z1594,Z1594⟩,⟨(R u120 Z2856 120),Z7064,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z685,Z5472,Z685,Z685⟩,⟨Z1822,(R (R Z6312 u28 28) u80 80),Z1822,Z1822⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7416 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4554 u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5639 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2196,Z6626,Z2196,Z2196⟩,⟨Z3517,(R Z7690 u28 28),Z3517,Z3517⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5271,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R Z5830 u109 109),Z1375,Z1375⟩,⟨(R u116 Z2599 116),Z6901,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3864⟩,⟨⟨(R u65 Z431 65),(R (R Z5377 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u128 128),Z6108,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2942 57),Z7181,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5512 u107 107),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u116 Z1864 116),(R Z6363 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z3199 126),(R Z7483 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4642 u109 109)⟩,⟨⟨Z1082,(R Z5675 u107 107),Z1082,Z1082⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,⟨Z3614,(R Z7748 u28 28),Z3614,Z3614⟩,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5302,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1461,Z5862,Z1461,Z1461⟩,⟨(R u116 Z2649 116),(R (R Z6936 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3886⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R (R Z5396 u26 26) u90 90) u109 109),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1706,(R Z6194 u28 28),Z1706,Z1706⟩,⟨(R u121 Z2960 121),Z7274,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5557 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z6426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3256,(R Z7523 u28 28),Z3256,Z3256⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z1123,Z5696,Z1123,Z1123⟩,⟨(R Z2319 u46 46),(R Z6780 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3696,Z7820,Z3696,Z3696⟩,(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5328 u26 26) u90 90),Z287,Z287⟩,⟨(R u126 Z1541 126),Z5979,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2741,Z6988,Z2741,Z2741⟩,Z4114⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5419,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1763 u102 102),Z6248,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3029 57),Z7320,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4422⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5593,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),(R Z6538 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩,Z4959⟩,⟨⟨Z1193,Z5772,Z1193,Z1193⟩,⟨(R (R Z2451 u79 79) u109 109),Z6811,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3762,(R (R Z5193 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5240,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,(R (R Z5812 u107 107) u117 117),Z1341,Z1341⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1603 u79 79),(R Z6044 u80 80),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2877 u117 117),(R (R Z7072 u28 28) u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z696,(R Z5480 u107 107),Z696,Z696⟩,⟨(R u40 Z1829 40),(R Z6322 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z3120 u128 128),(R Z7437 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4582⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5648 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2210,Z6650,Z2210,Z2210⟩,⟨Z3545,Z7708,Z3545,Z3545⟩,Z5056⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5279 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1386,Z5838,Z1386,Z1386⟩,⟨Z2625,Z6918,Z2625,Z2625⟩,Z3874⟩,⟨⟨(R u76 Z467 76),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6126,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2947 57),(R Z7199 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5522,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6378,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u126 Z3207 126),Z7497,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4654⟩,⟨⟨(R Z1098 u30 30),(R Z5680 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2280,Z6741,Z2280,Z2280⟩,⟨Z3620,(R Z7758 u28 28),Z3620,Z3620⟩,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z5314 u26 26) u90 90),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1484,(R Z5871 u117 117),Z1484,Z1484⟩,⟨(R u116 Z2694 116),(R Z6940 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u76 Z580 76),(R (R Z5401 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u38 Z1723 38),Z6206,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2964 121),(R Z7294 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4316⟩,⟨⟨(R u65 Z856 65),(R Z5568 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6446,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z3260 u128 128),Z7539,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4929 u109 109)⟩,⟨⟨Z1127,(R Z5704 u117 117),Z1127,Z1127⟩,⟨(R u126 Z2393 126),(R Z6785 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3712,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z5333 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1553,(R Z5990 u28 28),Z1553,Z1553⟩,⟨(R u62 Z2777 62),(R Z6997 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z631,Z5426,Z631,Z631⟩,⟨Z1779,Z6258,Z1779,Z1779⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4462⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5609 u109 109),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2167,(R Z6548 u28 28),Z2167,Z2167⟩,⟨Z3357,(R Z7596 u28 28),Z3357,Z3357⟩,(R Z5013 u109 109)⟩,⟨⟨(R u120 Z1212 120),Z5781,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u40 Z2459 40),Z6818,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3778,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1363 u28 28),(R (R Z5819 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z6886 u80 80),Z2560,Z2560⟩,Z3840⟩,⟨⟨(R u1 Z396 1),(R (R Z5358 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1614,(R Z6062 u28 28),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7078 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4226⟩,⟨⟨(R Z702 u80 80),Z5494,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1842 u52 52),(R Z6338 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7457 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4598 u107 107)⟩,⟨⟨Z1070,Z5666,Z1070,Z1070⟩,⟨Z2244,Z6713,Z2244,Z2244⟩,⟨Z3575,(R Z7733 u28 28),Z3575,Z3575⟩,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5288 u109 109) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨(R Z2634 u52 52),(R Z6922 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3878⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1692 65),Z6146,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2952 121),Z7220,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z811,Z5527,Z811,Z811⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6406,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z3211,Z7503,Z3211,Z3211⟩,Z4672⟩,⟨⟨Z1104,(R Z5686 u109 109),Z1104,Z1104⟩,⟨(R u76 Z2286 76),Z6751,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3647,Z7778,Z3647,Z3647⟩,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6952,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4084⟩,⟨⟨(R u76 Z587 76),(R (R Z5406 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1740,Z6222,Z1740,Z1740⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7299 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z885 u26 26),Z5576,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7561,Z3318,Z3318⟩,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,Z3722,(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5338 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u15 Z1565 15),Z6002,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u62 Z2790 62),Z7037,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4136 u84 84)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5434 u107 107),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1813 u107 107),Z6272,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3048 121),(R Z7398 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4482 u109 109)⟩,⟨⟨(R Z967 u84 84),Z5616,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2177,(R Z6566 u28 28),Z2177,Z2177⟩,⟨Z3415,Z7609,Z3415,Z3415⟩,(R Z5030 u109 109)⟩,⟨⟨(R u120 Z1224 120),(R (R Z5791 u107 107) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6832,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3784,(R (R Z5203 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5220,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1250 57),(R Z5801 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6844 u28 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3801⟩,⟨⟨(R u71 Z328 71),(R (R Z5345 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1586,Z6018,Z1586,Z1586⟩,⟨Z2825,Z7059,Z2825,Z2825⟩,(R Z4162 u84 84)⟩,⟨⟨Z663,Z5452,Z663,Z663⟩,⟨Z1818,(R Z6298 u80 80),Z1818,Z1818⟩,⟨Z3071,(R Z7412 u80 80),Z3071,Z3071⟩,Z4506⟩,⟨⟨Z976,Z5632,Z976,Z976⟩,⟨Z2187,Z6602,Z2187,Z2187⟩,⟨Z3505,(R Z7643 u28 28),Z3505,Z3505⟩,Z5040⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5256,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1372,(R Z5826 u109 109),Z1372,Z1372⟩,⟨(R Z2586 u52 52),Z6892,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3861⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1634,Z6086,Z1634,Z1634⟩,⟨(R u57 Z2939 57),Z7154,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4252⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5508,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u116 Z1858 116),Z6358,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7465 u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4618 u107 107)⟩,⟨⟨Z1076,(R (R Z5672 u107 107) u109 109),Z1076,Z1076⟩,⟨Z2253,Z6719,Z2253,Z2253⟩,⟨Z3594,(R Z7742 u28 28),Z3594,Z3594⟩,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u76 Z1439 76),Z5856,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2645 116),(R Z6932 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3883⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u65 Z1701 65),Z6178,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2957 121),(R Z7250 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z5546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z6416,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3235 u64 64),(R Z7512 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4716 u117 117)⟩,⟨⟨Z1118,Z5692,Z1118,Z1118⟩,⟨Z2313,(R Z6764 u80 80),Z2313,Z2313⟩,⟨Z3677,Z7812,Z3677,Z3677⟩,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5325 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u126 Z1530 126),Z5974,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2731,(R Z6972 u28 28),Z2731,Z2731⟩,Z4100⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1760 u102 102),(R Z6236 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3020 57),Z7309,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4404⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5588,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6522,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2435,(R Z6808 u28 28),Z2435,Z2435⟩,Z3738,(R Z5182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5230,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R Z5806 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2518 57),Z6860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3818⟩,⟨⟨(R u71 Z361 71),(R (R Z5350 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1597,Z6038,Z1597,Z1597⟩,⟨(R u120 Z2859 120),(R Z7068 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4184 u84 84)⟩,⟨⟨Z686,(R (R Z5473 u107 107) u109 109),Z686,Z686⟩,⟨(R u40 Z1823 40),(R Z6314 u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7419 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4560 u109 109)⟩,⟨⟨Z1023,Z5642,Z1023,Z1023⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,⟨Z3521,(R Z7691 u28 28),Z3521,Z3521⟩,Z5046⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5273 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1377,(R (R Z5833 u109 109) u117 117),Z1377,Z1377⟩,⟨(R u116 Z2602 116),Z6909,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩,⟨⟨Z436,(R (R (R Z5378 u26 26) u90 90) u117 117),Z436,Z436⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6112 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2943 57),(R Z7189 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5515,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R Z1866 u104 104),Z6368,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z3204 126),Z7489,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4644 u109 109)⟩,⟨⟨Z1086,(R (R Z5676 u107 107) u117 117),Z1086,Z1086⟩,⟨(R Z2264 u12 12),Z6732,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3615,(R Z7750 u28 28),Z3615,Z3615⟩,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5308 u117 117),Z141,Z141⟩,⟨Z1464,(R Z5864 u117 117),Z1464,Z1464⟩,⟨Z2658,(R Z6937 u80 80),Z2658,Z2658⟩,(R Z4052 u84 84)⟩,⟨⟨(R u76 Z574 76),(R (R Z5397 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1712,Z6198,Z1712,Z1712⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5558 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z6434,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3257,(R Z7524 u28 28),Z3257,Z3257⟩,(R Z4914 u84 84)⟩,⟨⟨Z1124,(R Z5698 u117 117),Z1124,Z1124⟩,⟨(R Z2320 u46 46),(R Z6781 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3707,Z7827,Z3707,Z3707⟩,(R Z5156 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5330 u26 26) u90 90),Z290,Z290⟩,⟨(R u126 Z1542 126),Z5984,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2744,(R Z6993 u28 28),Z2744,Z2744⟩,Z4116⟩,⟨⟨Z599,Z5421,Z599,Z599⟩,⟨(R Z1764 u102 102),Z6252,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3030 57),(R Z7322 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4434 u107 107)⟩,⟨⟨Z917,(R Z5594 u117 117),Z917,Z917⟩,⟨(R Z2159 u46 46),(R Z6542 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩,Z4977⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z5773,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6814,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3763,(R (R Z5195 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5241,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1353,(R Z5816 u107 107),Z1353,Z1353⟩,⟨(R u121 Z2542 121),Z6878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨Z387,(R (R (R Z5355 u26 26) u90 90) u109 109),Z387,Z387⟩,⟨(R Z1604 u79 79),Z6046,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7073 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4196⟩,⟨⟨(R Z699 u80 80),(R Z5486 u109 109),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u40 Z1831 40),(R Z6326 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z3124,(R (R Z7446 u28 28) u80 80),Z3124,Z3124⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5663 u107 107),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2212,Z6670,Z2212,Z2212⟩,⟨Z3550,Z7714,Z3550,Z3550⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5283 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,(R Z5839 u117 117),Z1388,Z1388⟩,⟨Z2629,Z6919,Z2629,Z2629⟩,Z3875⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),(R Z6130 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2948 57),Z7203,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R u15 Z762 15),(R Z5523 u107 107),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6386,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),Z7498,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4660 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z5681 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u76 Z2281 76),Z6748,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3642,(R Z7763 u28 28),Z3642,Z3642⟩,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5315 u26 26) u90 90),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1485,Z5898,Z1485,Z1485⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6942 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4064⟩,⟨⟨(R u76 Z581 76),(R (R Z5402 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u38 Z1724 38),Z6208,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7295 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4322⟩,⟨⟨Z859,Z5570,Z859,Z859⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R Z6454 u28 28),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56)⟩,⟨(R Z3261 u128 128),Z7542,(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4933 u117 117)⟩,⟨⟨Z1128,Z5707,Z1128,Z1128⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6786 u80 80),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3713,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z5334 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1554,(R Z5992 u28 28),Z1554,Z1554⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7009,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5427 u117 117),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6260,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z3034 57),Z7339,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4466⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5610,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z2171,(R Z6554 u28 28),Z2171,Z2171⟩,⟨Z3359,Z7601,Z3359,Z3359⟩,Z5019⟩,⟨⟨(R u120 Z1217 120),(R Z5784 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2461,Z6820,Z2461,Z2461⟩,Z3780,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5249 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1364 u28 28),(R Z5821 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2581 u52 52),Z6887,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3854⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6068,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7088,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z4228⟩,⟨⟨Z703,(R Z5495 u117 117),Z703,Z703⟩,⟨Z1846,(R Z6340 u80 80),Z1846,Z1846⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7458 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4604 u107 107)⟩,⟨⟨(R Z1072 u117 117),Z5667,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2245,Z6714,Z2245,Z2245⟩,⟨Z3579,(R Z7737 u28 28),Z3579,Z3579⟩,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5290 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨(R Z2635 u52 52),Z6923,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3879⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z6154,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2953 121),Z7223,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5528 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6409 u28 28),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z3231,Z7505,Z3231,Z3231⟩,Z4676⟩,⟨⟨Z1105,Z5687,Z1105,Z1105⟩,⟨(R u76 Z2287 76),Z6752,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5320 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1496,Z5964,Z1496,Z1496⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6953,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u76 Z588 76),(R (R Z5407 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1746,Z6224,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7300 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4348⟩,⟨⟨Z887,(R Z5577 u117 117),Z887,Z887⟩,⟨(R u57 Z2095 57),Z6484,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z5759 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2407,(R Z6796 u28 28),Z2407,Z2407⟩,Z3729,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5340 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1566,Z6004,Z1566,Z1566⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7054,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨Z652,Z5437,Z652,Z652⟩,⟨Z1814,Z6278,Z1814,Z1814⟩,⟨(R u121 Z3055 121),(R Z7399 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4486⟩,⟨⟨(R Z968 u84 84),(R (R Z5617 u107 107) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,⟨Z3422,Z7614,Z3422,Z3422⟩,(R Z5031 u109 109)⟩,⟨⟨(R u120 Z1228 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2481,Z6835,Z2481,Z2481⟩,Z3786,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24518 ok24518)
