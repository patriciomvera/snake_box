import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918473160097832) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 1130494775330652172) (lf 59926403964965) (lf 59926403964965)) (node (lf 9224371956933029675210) (lf 999876089398820876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522871)) (node (node (lf 79791760605869320014209030) (lf 981884780365168694) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617327796375) (lf 1130507971080994852) (lf 100617327796375) (lf 100617327796375)) (node (lf 13208400238163494748198) (lf 828755799991205910) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342703)) (node (node (lf 83572884127876) (lf 126450951569466) (lf 83572884127876) (lf 83572884127876)) (node (lf 15235342531) (lf 138001460871230) (lf 15235342531) (lf 15235342531)) (node (lf 2007269) (lf 7305766427282834440228) (lf 2007269) (lf 2007269)) (lf 12214919222)) (node (node (lf 6644129827) (lf 136354072559706) (lf 6644129827) (lf 6644129827)) (node (lf 990904631520952460) (lf 7231889363602151653384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3514795) (lf 891817185730150462) (lf 3514795) (lf 3514795)) (lf 1144039658134208523))) (node (node (node (lf 1204359) (lf 123152416636968) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 134700106907668) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 693635712381304852) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 1155085) (lf 119858981978166) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 1103492970520854566) (lf 34638576050203) (lf 34638576050203)) (node (lf 61030211084363) (lf 6125057707475405668378) (lf 61030211084363) (lf 61030211084363)) (lf 3375485)) (node (node (lf 1253401) (lf 8412697187890150195264) (lf 1253401) (lf 1253401)) (node (lf 12027628456416746422278) (lf 138002266177610) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023607) (lf 882806693175001126) (lf 2023607) (lf 2023607)) (lf 125353654517818)) (node (node (lf 88255274378863047984037892) (lf 139654620758136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843407) (lf 855758701897170952) (lf 1843407) (lf 1843407)) (lf 3260687) (lf 109961363914776))) (node (node (node (lf 2483134469) (lf 105564659515436) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681343016) (lf 1130494776001740822) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1843297) (lf 765693306419363860) (lf 1843297) (lf 1843297)) (lf 3211609)) (node (node (lf 385055) (lf 9371981917422762115126) (lf 385055) (lf 385055)) (node (lf 69823216705591) (lf 16443179056) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693613) (lf 891813891624452122) (lf 7315693613) (lf 7315693613)) (lf 10201686040)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (node (lf 1646791) (lf 7305577260705321746440) (lf 1646791) (lf 1646791)) (node (lf 893021) (lf 93464394334250) (lf 893021) (lf 893021)) (lf 112159515033676)) (node (node (lf 88859811120685952352403462) (lf 1144039658134257764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966907031) (lf 666609716570521612) (lf 14966907031) (lf 14966907031)) (lf 3440925) (lf 918828887084204072))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 138001058578458) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 81371243151380) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 1812127763) (lf 1026932871938015290) (lf 1812127763) (lf 1812127763)) (node (lf 21475369022) (lf 138001461477438) (lf 21475369022) (lf 21475369022)) (node (lf 13651140118577370775602) (lf 765702099828031524) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 9329000488)) (node (node (lf 4228112407) (lf 13691076684) (lf 4228112407) (lf 4228112407)) (node (lf 8043708269824413548682) (lf 693629115311538184) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140204511772894) (lf 909834881834975280) (lf 140204511772894) (lf 140204511772894)) (lf 16644137080)) (node (node (lf 58827831877675) (lf 134702523547656) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 7010501415318493364236) (lf 1794139) (lf 1794139)) (lf 3309867) (lf 475176)))) (node (node (node (node (lf 155659) (lf 15301640232) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 138001058463756) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956382669815962) (lf 101164465897484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473723)) (node (node (lf 109960357789828) (lf 105565330604086) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 1130525563267301412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 82469278056470) (lf 15503777959) (lf 15503777959)) (lf 3424627)) (node (node (lf 10201768068) (lf 139646433312826) (lf 10201768068) (lf 10201768068)) (node (lf 55530505183301) (lf 138001863344196) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121147447) (lf 891802892078989348) (lf 8121147447) (lf 8121147447)) (lf 1026920779927552054)) (node (node (lf 12013854883) (lf 15033253984) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 101164196954120) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 999906875724726340) (lf 3211529) (lf 3211529)) (lf 10200875032))) (node (node (node (lf 1335435) (lf 1144050653250650152) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 1130507970007253012) (lf 4228243495) (lf 4228243495)) (node (lf 12913288357932668928030) (lf 7453223277486374420500) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162439)) (node (node (lf 112711552835717) (lf 12214681654) (lf 112711552835717) (lf 112711552835717)) (node (lf 11585104751532957843482) (lf 1130525563401519142) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930564976683) (lf 7453223280784909303834) (lf 59930564976683) (lf 59930564976683)) (lf 3473789)) (node (node (lf 48929945329673) (lf 9371927879724791709760) (lf 48929945329673) (lf 48929945329673)) (node (lf 13490512067) (lf 138003608354910) (lf 13490512067) (lf 13490512067)) (node (lf 206716307161176) (lf 999900283486847014) (lf 206716307161176) (lf 206716307161176)) (lf 139647305891898)) (node (node (lf 1026915284114751620) (lf 8486529214475047567450) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843401) (lf 74774173384712) (lf 1843401) (lf 1843401)) (lf 3211543) (lf 125354526933016))) (node (node (node (lf 4630814725) (lf 9150485875051465343020) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 138001058545686) (lf 1466419) (lf 1466419)) (node (lf 193520556818520) (lf 81369766428692) (lf 193520556818520) (lf 193520556818520)) (lf 3440987)) (node (node (lf 1695883) (lf 918839882200645690) (lf 1695883) (lf 1695883)) (node (lf 96114251527134608856825886) (lf 134703328297008) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69826438291535) (lf 855768597501820954) (lf 69826438291535) (lf 69826438291535)) (lf 94560953106443)) (node (node (lf 10403070090) (lf 139651399532616) (lf 10403070090) (lf 10403070090)) (node (lf 13490495625) (lf 666607519023661064) (lf 13490495625) (lf 13490495625)) (node (lf 2007261) (lf 855777393594843178) (lf 2007261) (lf 2007261)) (lf 14630871130)) (node (node (lf 1035923583015338118) (lf 1103463281693196296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135254830104726) (lf 6272568601973985820684) (lf 135254830104726) (lf 135254830104726)) (lf 3162407) (lf 1026915279751708712))) (node (node (node (lf 581639) (lf 9150566939844758159404) (lf 581639) (lf 581639)) (node (lf 65425170161703) (lf 1130514567479771162) (lf 65425170161703) (lf 65425170161703)) (node (lf 1603336999258325028) (lf 8191048005539336503318) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 14161191059) (lf 15435874362) (lf 14161191059) (lf 14161191059)) (node (lf 12953559225) (lf 138002266783818) (lf 12953559225) (lf 12953559225)) (node (lf 2056439) (lf 7453250307880231714852) (lf 2056439) (lf 2056439)) (lf 819749699509993516)) (node (node (lf 1573016) (lf 8486484170782192386124) (lf 1573016) (lf 1573016)) (node (lf 981897982089117834) (lf 7231862342004387381256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3162371) (lf 122052099637296) (lf 3162371) (lf 3162371)) (lf 1008926172627337306)) (node (node (lf 90068884478223274941366282) (lf 1103489669972656136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398278171) (lf 828753600296828940) (lf 51133398278171) (lf 51133398278171)) (lf 3178801) (lf 7114014760)))) (node (node (node (node (lf 548883) (lf 17046683688) (lf 548883) (lf 548883)) (node (lf 95119165653132) (lf 134699570364428) (lf 95119165653132) (lf 95119165653132)) (node (lf 761947) (lf 8191246158425383026700) (lf 761947) (lf 761947)) (lf 3244351)) (node (node (lf 106507) (lf 9150449851752004452406) (lf 106507) (lf 106507)) (node (lf 106115288719513) (lf 137999849750566) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504023753) (lf 855766398478565398) (lf 15504023753) (lf 15504023753)) (lf 3408249)) (node (node (lf 10256524826167014998022) (lf 119859653066816) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1026932878649893058) (lf 1130514570432561222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114800375) (lf 765703199339659302) (lf 17114800375) (lf 17114800375)) (lf 1144014370239397942)) (node (node (lf 1351717) (lf 15301689444) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 74772696662024) (lf 1695947) (lf 1695947)) (node (lf 3326217) (lf 111058057101386) (lf 3326217) (lf 3326217)) (lf 100065759117336))) (node (node (node (lf 1597603) (lf 8412535047308448284716) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 1103490770289606676) (lf 12819226795) (lf 12819226795)) (node (lf 15101321423) (lf 828753600833699860) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 112161729912970) (lf 8412697182392592056374) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (node (lf 109412288176133265261609034) (lf 828755800259641370) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3383707)) (node (node (lf 101715094462613) (lf 9371972915721065496640) (lf 101715094462613) (lf 101715094462613)) (node (lf 8486430125394151096454) (lf 6272523563778688778248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056315) (lf 7305793449980110340134) (lf 2056315) (lf 2056315)) (lf 105560230330379)) (node (node (lf 30239724216359) (lf 1035947768177016922) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (lf 3326231) (lf 139648178307096))) (node (node (node (lf 13221568645) (lf 918828889097732140) (lf 13221568645) (lf 13221568645)) (node (lf 3959873587) (lf 134700241453078) (lf 3959873587) (lf 3959873587)) (node (lf 1843421) (lf 7453340371076686266388) (lf 1843421) (lf 1843421)) (lf 3277151)) (node (node (lf 113261375733894) (lf 105560230330426) (lf 113261375733894) (lf 113261375733894)) (node (lf 140200686117039) (lf 138002265882672) (lf 140200686117039) (lf 140200686117039)) (node (lf 1007735) (lf 891797394520850458) (lf 1007735) (lf 1007735)) (lf 327687)) (node (node (lf 119857170497674) (lf 9150593976835685220424) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979639883) (lf 7453160220494521352200) (lf 58829979639883) (lf 58829979639883)) (node (lf 2089087) (lf 909820589123387434) (lf 2089087) (lf 2089087)) (lf 15436144742)) (node (node (lf 26940786663461) (lf 1130488177992351752) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526963769417) (lf 675616915825278988) (lf 66526963769417) (lf 66526963769417)) (lf 3309863) (lf 1144008871808172072))) (node (node (node (lf 1630343) (lf 9371972904725949218860) (lf 1630343) (lf 1630343)) (node (lf 11437512780695877238806) (lf 1103473179177041956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1099004218327990436) (lf 7305649325995941199894) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457383)) (node (node (lf 12013756563) (lf 1008926169741606970) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 16845832302) (lf 5033730115) (lf 5033730115)) (node (lf 2056419) (lf 855774093315014692) (lf 2056419) (lf 2056419)) (lf 11543863340)) (node (node (lf 15033958552) (lf 9371972922318135263308) (lf 15033958552) (lf 15033958552)) (node (lf 13758980293) (lf 6272640657369000624136) (lf 13758980293) (lf 13758980293)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 1144034161448697946)) (node (node (lf 783720904639398026) (lf 1130514566271811592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (lf 3375413) (lf 981890277923356712)))) (node (node (node (node (lf 1138821) (lf 119853881704488) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1130488178797658132) (lf 1433647) (lf 1433647)) (node (lf 15101305051) (lf 6124994653782087483412) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 1155211) (lf 8265060179407863906358) (lf 1155211) (lf 1155211)) (node (lf 105565532897432) (lf 1103486373450989606) (lf 105565532897432) (lf 105565532897432)) (node (lf 2040037) (lf 891795195497594902) (lf 2040037) (lf 2040037)) (lf 3506553)) (node (node (lf 10268893331) (lf 12885770304) (lf 10268893331) (lf 10268893331)) (node (lf 1026932878649892996) (lf 138001997742150) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2089207) (lf 891803990382477350) (lf 2089207) (lf 2089207)) (lf 119855827861562)) (node (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 909828288926007304) (lf 14966972619) (lf 14966972619)) (lf 3293453) (lf 105563317338136))) (node (node (node (lf 1409359877) (lf 1026915279751823404) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605737) (lf 134700107235348) (lf 35737416605737) (lf 35737416605737)) (node (lf 17114587355) (lf 747678909386244116) (lf 17114587355) (lf 17114587355)) (lf 3244363)) (node (node (lf 647185) (lf 9371927874227233570870) (lf 647185) (lf 647185)) (node (lf 69823350956087) (lf 134701583630378) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315742821) (lf 909811792090628122) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 10268876937) (lf 112163608428616) (lf 10268876937) (lf 10268876937)) (node (lf 48933166964745) (lf 8190984947447971807240) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007675) (lf 999890383050309670) (lf 1007675) (lf 1007675)) (lf 1008916276754251848)) (node (node (lf 88858040197222780681601030) (lf 9372063002007264231514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728659) (lf 7010429357724455305228) (lf 1728659) (lf 1728659)) (lf 3195163) (lf 9372062965723380514840))) (node (node (node (lf 11074183301) (lf 125355869110316) (lf 11074183301) (lf 11074183301)) (node (lf 3422855189) (lf 1130494776270176282) (lf 3422855189) (lf 3422855189)) (node (lf 15504023779) (lf 7453376399873705295892) (lf 15504023779) (lf 15504023779)) (lf 3375457)) (node (node (lf 1204243) (lf 1117002666804314170) (lf 1204243) (lf 1204243)) (node (lf 139650863194286) (lf 138003608223792) (lf 139650863194286) (lf 139650863194286)) (node (lf 1007715) (lf 828753601907441700) (lf 1007715) (lf 1007715)) (lf 123154362794024)) (node (node (lf 156136825372684) (lf 119860458373196) (lf 156136825372684) (lf 156136825372684)) (node (lf 99740291233317385855918090) (lf 693629112627183624) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 14093884496544902529086) (lf 12348932144) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 868363)) (node (node (lf 1333091880732508196) (lf 1130494775062216712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1549291054346862616) (lf 828747003226963980) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3162411) (lf 1026920777309929512))) (node (node (node (lf 79790579942186610048679940) (lf 1144008871808679980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091735) (lf 137999715532836) (lf 105015777091735) (lf 105015777091735)) (node (lf 65428391780391) (lf 7305658333195195957270) (lf 65428391780391) (lf 65428391780391)) (lf 3457387)) (node (node (lf 1677893651) (lf 1117012562409111610) (lf 1677893651) (lf 1677893651)) (node (lf 13356277955) (lf 1130514569895690302) (lf 13356277955) (lf 13356277955)) (node (lf 1859763) (lf 90165859450916) (lf 1859763) (lf 1859763)) (lf 1116987274916986924)) (node (node (lf 3422855203) (lf 123159932829786) (lf 3422855203) (lf 3422855203)) (node (lf 14832738501) (lf 7453232278088559411208) (lf 14832738501) (lf 14832738501)) (node (lf 3318163) (lf 122058139484248) (lf 3318163) (lf 3318163)) (lf 123154631311456)) (node (node (lf 1417261) (lf 137997836992520) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 855760899175481356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522869) (lf 1144019866924613672))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015272) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 1130496974353940492) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956933029675162) (lf 855785093665898508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035)) (node (node (lf 110511187370117) (lf 1026920777309962294) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015642742935) (lf 1130514568150859812) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007367) (lf 7453250300183650320406) (lf 15504007367) (lf 15504007367)) (lf 3482023)) (node (node (lf 10201768082) (lf 1117019159478976570) (lf 10201768082) (lf 10201768082)) (node (lf 15235375299) (lf 1103490773510832196) (lf 15235375299) (lf 15235375299)) (node (lf 2023543) (lf 7453340379872779288612) (lf 2023543) (lf 2023543)) (lf 12214951990)) (node (node (lf 11208532131) (lf 139652607492186) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7305676339897124077576) (lf 1695823) (lf 1695823)) (node (lf 3547567) (lf 909831584239665214) (lf 3547567) (lf 3547567)) (lf 139646433312779))) (node (node (node (lf 1335431) (lf 1117015860944044072) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 134702523645972) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701915) (lf 6125057704176870785044) (lf 69825498701915) (lf 69825498701915)) (lf 3178821)) (node (node (lf 3020038157) (lf 123157516910646) (lf 3020038157) (lf 3020038157)) (node (lf 32439015923739) (lf 1130514568285077542) (lf 32439015923739) (lf 32439015923739)) (node (lf 61030211084331) (lf 6272631660065350516762) (lf 61030211084331) (lf 61030211084331)) (lf 3391869)) (node (node (lf 13745439023113) (lf 8486484164185122619456) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217785703672605851654) (lf 134705073340504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929)) (lf 126453166161978)) (node (node (lf 125905692565667) (lf 8412724223781565628506) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101173961) (lf 891787498916200456) (lf 15101173961) (lf 15101173961)) (lf 3293455) (lf 112160387203096))) (node (node (node (lf 4630618117) (lf 7527172396562072010796) (lf 4630618117) (lf 4630618117)) (node (lf 11215841098488869093392) (lf 1130496975025029142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1585320401457348696) (lf 882786895388868628) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277145)) (node (node (lf 647199) (lf 1116992771199942710) (lf 647199) (lf 647199)) (node (lf 69823216705567) (lf 16845832240) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315497005) (lf 909828290133966874) (lf 7315497005) (lf 7315497005)) (lf 1116976279532273688)) (node (node (lf 6107389979) (lf 125357748158536) (lf 6107389979) (lf 6107389979)) (node (lf 13490512009) (lf 7453151213295266594824) (lf 13490512009) (lf 13490512009)) (node (lf 208915397443676) (lf 909828291207708714) (lf 208915397443676) (lf 208915397443676)) (lf 1144026464867303500)) (node (node (lf 127005338427555) (lf 1144050653250650218) (lf 127005338427555) (lf 127005338427555)) (node (lf 16577519767) (lf 8191020978444014092300) (lf 16577519767) (lf 16577519767)) (lf 3490077) (lf 11543085096))) (node (node (node (lf 73735) (lf 8412697176895033917484) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 1130507970409906202) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 10134659219) (lf 14630469690) (lf 10134659219) (lf 10134659219)) (node (lf 21475369008) (lf 134703329247300) (lf 21475369008) (lf 21475369008)) (node (lf 2023669) (lf 828755800930730020) (lf 2023669) (lf 2023669)) (lf 136348502523944)) (node (node (lf 6375596055) (lf 136353133035596) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 6272631650169745866760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140204511772862) (lf 107758045659184) (lf 140204511772862) (lf 140204511772862)) (lf 17046757502)) (node (node (lf 58827831894059) (lf 138001058430984) (lf 58827831894059) (lf 58827831894059)) (node (lf 52233044189259) (lf 7305649320498383061004) (lf 52233044189259) (lf 52233044189259)) (lf 3326251) (lf 119852807700520)))) (node (node (node (node (lf 286731) (lf 15435874344) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 1130507969470382092) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810525) (lf 7305766414088694906892) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 900803497552822404) (lf 8043645207327418089526) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076626847213796245654) (lf 137999716040740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108012517094375590) (lf 909828289865531414) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539315)) (node (node (lf 1237015) (lf 1144050653250650170) (lf 1237015) (lf 1237015)) (node (lf 55530236715013) (lf 1103503967650562116) (lf 55530236715013) (lf 55530236715013)) (node (lf 8523800679) (lf 909817290588504100) (lf 8523800679) (lf 8523800679)) (lf 100064887128118)) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 882780298319101960) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 107759522218052) (lf 3227913) (lf 3227913)) (lf 981868287690604568))) (node (node (node (lf 1597579) (lf 7527091331768779194412) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 1103489670777962516) (lf 7449468967) (lf 7449468967)) (node (lf 12913288357382577569822) (lf 738671708655091732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211591)) (node (node (lf 94567463469188) (lf 136351656640566) (lf 94567463469188) (lf 94567463469188)) (node (lf 11585104749883086422042) (lf 137999850258470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 61030076801099) (lf 828753601236353050) (lf 61030076801099) (lf 61030076801099)) (lf 3506557)) (node (node (lf 1261056275853246472) (lf 9150593972437638709312) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15503794375) (lf 5460866824533992112136) (lf 15503794375) (lf 15503794375)) (node (lf 25233924184) (lf 101166210727974) (lf 25233924184) (lf 25233924184)) (lf 12885426183)) (node (node (lf 125355399856260) (lf 1026940568922259546) (lf 125355399856260) (lf 125355399856260)) (node (lf 123159128408264) (lf 5534689831825006821388) (lf 123159128408264) (lf 123159128408264)) (lf 3227927) (lf 126454038577176))) (node (node (node (lf 9463472261) (lf 9371846803936382615596) (lf 9463472261) (lf 9463472261)) (node (lf 450611) (lf 1130507970141470742) (lf 450611) (lf 450611)) (node (lf 193520556802136) (lf 855785094202769428) (lf 193520556802136) (lf 193520556802136)) (lf 3490139)) (node (node (lf 1433735) (lf 12885426234) (lf 1433735) (lf 1433735)) (node (lf 96114251522628260181950494) (lf 134703462531120) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13503516619794991923246) (lf 8191210137324945391642) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328481320)) (node (node (lf 119857170497674) (lf 981894677043822664) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646729) (lf 6051207670890045292552) (lf 1646729) (lf 1646729)) (node (lf 2007229) (lf 7305793452179133595690) (lf 2007229) (lf 2007229)) (lf 15033491552)) (node (node (lf 1035927981061849222) (lf 1130484879457419272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135254024700054) (lf 675616913140924428) (lf 135254024700054) (lf 135254024700054)) (lf 3211559) (lf 1035922479140667432))) (node (node (node (lf 1122439) (lf 8412724198492798189612) (lf 1122439) (lf 1122439)) (node (lf 65425170161687) (lf 137999044771866) (lf 65425170161687) (lf 65425170161687)) (node (lf 1603340847750348836) (lf 6272631657866327261206) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3359079)) (node (node (lf 10403111059) (lf 868410) (lf 10403111059) (lf 10403111059)) (node (lf 106115624304824) (lf 16443179096) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023651) (lf 765702102512386084) (lf 2023651) (lf 2023651)) (lf 94561892663303)) (node (node (lf 1835160) (lf 8412724216084984234060) (lf 1835160) (lf 1835160)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (node (lf 3187075) (lf 7382695984) (lf 3187075) (lf 3187075)) (lf 119856096428122)) (node (node (lf 90068884532267570048622602) (lf 1130511267736879112) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51133398212635) (lf 7305658327697637818380) (lf 51133398212635) (lf 51133398212635)) (lf 3211569) (lf 136347495383080)))) (node (node (node (node (lf 548899) (lf 1008926169741606952) (lf 548899) (lf 548899)) (node (lf 103365704237196) (lf 1103503963892465676) (lf 103365704237196) (lf 103365704237196)) (node (lf 6510321741) (lf 909804096448970764) (lf 6510321741) (lf 6510321741)) (lf 3277119)) (node (node (lf 221195) (lf 109963377180726) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 134702523793446) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040039) (lf 8191210135125922136086) (lf 2040039) (lf 2040039)) (lf 3424633)) (node (node (lf 10256632912558071889926) (lf 123158187999296) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 918844288368394372) (lf 134703462678598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055)) (lf 1105978)) (node (node (lf 2751766563) (lf 136354743648356) (lf 2751766563) (lf 2751766563)) (node (lf 1695943) (lf 855785093397463048) (lf 1695943) (lf 1695943)) (node (lf 3178765) (lf 122053173428312) (lf 3178765) (lf 3178765)) (lf 819738702179123224))) (node (node (node (lf 7158066364012550996100) (lf 9371765739143089799212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 1130512368053829652) (lf 12819226791) (lf 12819226791)) (node (lf 17114603743) (lf 7231871355800711905300) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 918828891447050372) (lf 8486484158687564480566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35738356244535) (lf 1130512369530224682) (lf 35738356244535) (lf 35738356244535)) (node (lf 109412288176133265261609002) (lf 7453250302382673575962) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408255)) (node (node (lf 10268893321) (lf 1116998268758081600) (lf 10268893321) (lf 10268893321)) (node (lf 1646665) (lf 630578717843881992) (lf 1646665) (lf 1646665)) (node (lf 1040507) (lf 882796792335859750) (lf 1040507) (lf 1040507)) (lf 1144019867797536832)) (node (node (lf 56628540153895) (lf 9371981937213971415130) (lf 56628540153895) (lf 56628540153895)) (node (lf 1522266157645053970) (lf 6272559594774731063308) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3408153) (lf 8412697165899917639704))) (node (node (node (lf 10000375941) (lf 9150503889449974857772) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 1130525562327777302) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 7453367392674450538516) (lf 6913040483) (lf 6913040483)) (lf 3293535)) (node (node (lf 1140957193) (lf 1116998268757737530) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833775) (lf 16442392624) (lf 140200551833775) (lf 140200551833775)) (node (lf 974947) (lf 909811793030365210) (lf 974947) (lf 974947)) (lf 1105960)) (node (node (lf 1812111373) (lf 9150620998433449492552) (lf 1812111373) (lf 1812111373)) (node (lf 58829979607107) (lf 675614716802023432) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826975227967) (lf 999892582073565226) (lf 69826975227967) (lf 69826975227967)) (lf 15435874315)) (node (node (lf 22542605918217) (lf 1103472077786349576) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287234073) (lf 6051225687487578062860) (lf 53332287234073) (lf 53332287234073)) (lf 3326247) (lf 100059450884136))) (node (node (node (lf 1122313) (lf 9150620983040286703660) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1130494776941264932) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 7453223278585886048278) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 14161240211) (lf 1026940568519524410) (lf 14161240211) (lf 14161240211)) (node (lf 5570601027) (lf 1130511271360757822) (lf 5570601027) (lf 5570601027)) (node (lf 2056403) (lf 882795691481890852) (lf 2056403) (lf 2056403)) (lf 1026915282100977708)) (node (node (lf 1335331) (lf 1035940071595622476) (lf 1335331) (lf 1335331)) (node (lf 14832738507) (lf 828753600028393480) (lf 14832738507) (lf 14832738507)) (node (lf 3252619) (lf 107764488273988) (lf 3252619) (lf 3252619)) (lf 1026943869403299936)) (node (node (lf 95669055742090) (lf 134699301928968) (lf 95669055742090) (lf 95669055742090)) (node (lf 50033349713947) (lf 7453250294686092181516) (lf 50033349713947) (lf 50033349713947)) (lf 3391797) (lf 1035933474257109032)))) (node (node (node (node (lf 1204357) (lf 1117012562409111592) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 1103472078591655956) (lf 3288719403) (lf 3288719403)) (node (lf 14832853197) (lf 7453160227091591118868) (lf 14832853197) (lf 14832853197)) (lf 3408193)) (node (node (lf 1269899) (lf 8412634131997808754742) (lf 1269899) (lf 1269899)) (node (lf 136352328261814) (lf 1130507971215212582) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876169) (lf 909809594007109654) (lf 1876169) (lf 1876169)) (lf 3539321)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (node (lf 1630279) (lf 134703731114058) (lf 1630279) (lf 1630279)) (node (lf 17114783927) (lf 909818389160394790) (lf 17114783927) (lf 17114783927)) (lf 119856096297018)) (node (node (lf 2751766533) (lf 139653412798566) (lf 2751766533) (lf 2751766533)) (node (lf 14966972615) (lf 101164197281800) (lf 14966972615) (lf 14966972615)) (lf 3162383) (lf 8043645190834743672856))) (node (node (node (lf 2483101701) (lf 94565114003500) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 1130525562193559572) (lf 35737416605713) (lf 35737416605713)) (node (lf 140202699612367) (lf 765693303735009300) (lf 140202699612367) (lf 140202699612367)) (lf 3293515)) (node (node (lf 253963) (lf 8412724203990356328502) (lf 253963) (lf 253963)) (node (lf 69823350956063) (lf 138000118513706) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315742797) (lf 84668301312026) (lf 7315742797) (lf 7315742797)) (lf 9328607239)) (node (node (lf 12416393365) (lf 8043699260418551283784) (lf 12416393365) (lf 12416393365)) (node (lf 48933166948361) (lf 6051198663690790535176) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089211) (lf 91266847801382) (lf 2089211) (lf 2089211)) (lf 13690830859)) (node (node (lf 88859811084653856798556166) (lf 1117015860944126048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (lf 3293467) (lf 819749693805658152))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (node (lf 20669939748) (lf 1103475377529241626) (lf 20669939748) (lf 20669939748)) (node (lf 15369789635) (lf 8191246162823429537812) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 1543675923) (lf 1144024264971190330) (lf 1543675923) (lf 1543675923)) (node (lf 139650796011694) (lf 16442572848) (lf 139650796011694) (lf 139650796011694)) (node (lf 1007667) (lf 7305658340891777351716) (lf 1007667) (lf 1007667)) (lf 125353654517800)) (node (node (lf 2080595991) (lf 123158993305676) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 828747002958528520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 14093884496544902398014) (lf 909831583300042800) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1138794)) (node (node (lf 1333088032240467976) (lf 1130496974085505032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1549304248956297240) (lf 7453178237092054122508) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3195179) (lf 100062672109608))) (node (node (node (lf 79791760533807327459983364) (lf 9372062976718496792620) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802505339063) (lf 134702523777060) (lf 135802505339063) (lf 135802505339063)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231)) (lf 3162479)) (node (node (lf 172051) (lf 1144034160575987770) (lf 172051) (lf 172051)) (node (lf 13624713411) (lf 134702925807678) (lf 13624713411) (lf 13624713411)) (node (lf 1728691) (lf 855785095276511268) (lf 1728691) (lf 1728691)) (lf 1144008872681259052)) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (node (lf 13758931085) (lf 747672310840082440) (lf 13758931085) (lf 13758931085)) (node (lf 3326211) (lf 12348932184) (lf 3326211) (lf 3326211)) (lf 1117015861950873696)) (node (node (lf 26941055131685) (lf 1103463281961631756) (lf 26941055131685) (lf 26941055131685)) (node (lf 104576584816600607743361050) (lf 891789696731316236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359031) (lf 13422362664))))) (node (node (node (node (node (lf 286725) (lf 14630469672) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 137998104920076) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029609626) (lf 909828289194442764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391803)) (node (node (lf 83572078723204) (lf 100062672142390) (lf 83572078723204) (lf 83572078723204)) (node (lf 7010591510958326464662) (lf 134701180977188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007335) (lf 765694405930991638) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 83572884127876) (lf 1144040757645852730) (lf 83572884127876) (lf 83572884127876)) (node (lf 8338874188302428700867) (lf 1130514570298343492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523817079) (lf 7305793448880598712356) (lf 8523817079) (lf 8523817079)) (lf 981884783653765174)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 7453250292487068925960) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 999903577189843006) (lf 3383707) (lf 3383707)) (lf 1144050654123114616))) (node (node (node (lf 1597575) (lf 136347495776296) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 138001058529300) (lf 4228243499) (lf 4228243499)) (node (lf 69825364451359) (lf 6272631656766815633428) (lf 69825364451359) (lf 69825364451359)) (lf 3195205)) (node (node (lf 5167751181) (lf 125356540198966) (lf 5167751181) (lf 5167751181)) (node (lf 11585104751532957909034) (lf 134701315194918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930565173323) (lf 738675004505620506) (lf 59930565173323) (lf 59930565173323)) (lf 3416479)) (node (node (lf 48929945346069) (lf 981890278997311552) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736546106405347334) (lf 16442572888) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 206716307161176) (lf 909828290939273254) (lf 206716307161176) (lf 206716307161176)) (lf 7114014731)) (node (node (lf 94569074278532) (lf 8486511200076538052698) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679561) (lf 909801897425715208) (lf 1679561) (lf 1679561)) (lf 3326223) (lf 119856968712216))) (node (node (node (lf 2483200005) (lf 109962706092076) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 134700241125398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457348696) (lf 891794094777827348) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 1144014369366818870) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 69823216672799) (lf 134702925594672) (lf 69823216672799) (lf 69823216672799)) (node (lf 69826438324327) (lf 101165405241370) (lf 69826438324327) (lf 69826438324327)) (lf 94560953106439)) (node (node (lf 50031738740763) (lf 13422641224) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646789) (lf 666607517547266056) (lf 1646789) (lf 1646789)) (node (lf 2056413) (lf 101166478983210) (lf 2056413) (lf 2056413)) (lf 14630838362)) (node (node (lf 127005875364007) (lf 1103458883646619656) (lf 127005875364007) (lf 127005875364007)) (node (lf 135254830104774) (lf 666609718046916620) (lf 135254830104774) (lf 135254830104774)) (lf 3522845) (lf 981879282806915112))) (node (node (node (lf 188423) (lf 8486484153190006341676) (lf 188423) (lf 188423)) (node (lf 34638307680279) (lf 1130511268944838682) (lf 34638307680279) (lf 34638307680279)) (node (lf 1603340847750594628) (lf 7453178242589612261398) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3424613)) (node (node (lf 10403094675) (lf 15033172026) (lf 10403094675) (lf 10403094675)) (node (lf 12953575613) (lf 134703463465030) (lf 12953575613) (lf 12953575613)) (node (lf 2007251) (lf 7010528450110397169700) (lf 2007251) (lf 2007251)) (lf 136348770959400)) (node (node (lf 6375858207) (lf 139651667968076) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300426) (lf 738665108900970504) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1148555360443547838) (lf 108857557303344) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 17046683659)) (node (node (lf 58827831861283) (lf 1103486371437723656) (lf 58827831861283) (lf 58827831861283)) (node (lf 52233044189211) (lf 7453223273088327909388) (lf 52233044189211) (lf 52233044189211)) (lf 3457325) (lf 125351036928040)))) (node (node (node (node (lf 548875) (lf 868392) (lf 548875) (lf 548875)) (node (lf 103915460010125) (lf 1130512367516958732) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510321755) (lf 7453340366678639755276) (lf 6510321755) (lf 6510321755)) (lf 3522875)) (node (node (lf 109961364447366) (lf 8412580088802280210486) (lf 109961364447366) (lf 109961364447366)) (node (lf 9076653869361651826838) (lf 1130496976098770982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 101165136805910) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (node (lf 11953832472922519257092) (lf 1130525565414785092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523800631) (lf 999889283538681892) (lf 8523800631) (lf 8523800631)) (lf 1116992772206690358)) (node (node (lf 12013887651) (lf 139653010145376) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 891787497708060680) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 999907975236354118) (lf 3260681) (lf 3260681)) (lf 83569997578264))) (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 882786899080019988) (lf 7449600047) (lf 7449600047)) (node (lf 15101321435) (lf 6272640663966070390804) (lf 15101321435) (lf 15101321435)) (lf 3227975)) (node (node (lf 112159649513604) (lf 139650191573046) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953559213) (lf 138000118186026) (lf 12953559213) (lf 12953559213)) (node (lf 61030076801067) (lf 7453232287984164061210) (lf 61030076801067) (lf 61030076801067)) (lf 3539325)) (node (node (lf 10268893333) (lf 1026926275271098432) (lf 10268893333) (lf 10268893333)) (node (lf 15503777987) (lf 6051162634893771505672) (lf 15503777987) (lf 15503777987)) (node (lf 16712130745) (lf 7453340380972290916390) (lf 16712130745) (lf 16712130745)) (lf 12885426187)) (node (node (lf 125355869642884) (lf 9150612001129799385178) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 10201415704))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 483379) (lf 1130512368188047382) (lf 483379) (lf 483379)) (node (lf 15101321437) (lf 909828289731313684) (lf 15101321437) (lf 15101321437)) (lf 3539291)) (node (node (lf 1695879) (lf 981890277923356730) (lf 1695879) (lf 1695879)) (node (lf 106115691372719) (lf 138001997414448) (lf 106115691372719) (lf 106115691372719)) (node (lf 13503584176538449985582) (lf 7305793443383040573466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 100064886702120)) (node (node (lf 14631002250) (lf 9150566955237920948296) (lf 14631002250) (lf 14631002250)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (node (lf 1810621) (lf 882798991359115306) (lf 1810621) (lf 1810621)) (lf 15033524320)) (node (node (lf 1035927981531652230) (lf 1103464381204840456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 135254830006422) (lf 7305586270103599759372) (lf 135254830006422) (lf 135254830006422)) (lf 3227943) (lf 94565113888808))) (node (node (node (lf 1237127) (lf 9150593961442522431532) (lf 1237127) (lf 1237127)) (node (lf 11437512784544503578662) (lf 1130525562596212762) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789605) (lf 738672805482364950) (lf 15369789605) (lf 15369789605)) (lf 3408231)) (node (node (lf 12013723795) (lf 16643981370) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 138003608961118) (lf 1597507) (lf 1597507)) (node (lf 2023635) (lf 765702103988781092) (lf 2023635) (lf 2023635)) (lf 94567328596012)) (node (node (lf 15033958552) (lf 1026932872340865100) (lf 15033958552) (lf 15033958552)) (node (lf 42336231399437) (lf 7453223270889304653832) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139)) (lf 1117012563684425818)) (node (node (lf 90068884532267569981440010) (lf 1130512367248523272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232909905995) (lf 7453232280287582666764) (lf 52232909905995) (lf 52232909905995)) (lf 3244337) (lf 139646432919592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1130525561656688652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794717) (lf 999876089399148556) (lf 794717) (lf 794717)) (lf 3309887)) (node (node (lf 352267) (lf 112162400469046) (lf 352267) (lf 352267)) (node (lf 136901614297241) (lf 101166210834470) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892553) (lf 7305793441184017317910) (lf 1892553) (lf 1892553)) (lf 3449251)) (node (node (lf 10256632915856673923078) (lf 125357211287616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412634141899923931268) (lf 1103503967784779846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712130743) (lf 7453250308979743342630) (lf 16712130743) (lf 16712130743)) (lf 475147)) (node (node (lf 6778298403) (lf 139653278580836) (lf 6778298403) (lf 6778298403)) (node (lf 1827023) (lf 882806691161735176) (lf 1827023) (lf 1827023)) (lf 3195149) (lf 10201022488))) (node (node (node (lf 1089541) (lf 11543199788) (lf 1089541) (lf 1089541)) (node (lf 104465350082726) (lf 1103492969312894996) (lf 104465350082726) (lf 104465350082726)) (node (lf 140202833862863) (lf 7305658332095684329492) (lf 140202833862863) (lf 140202833862863)) (lf 3162443)) (node (node (lf 139275) (lf 981884781439172662) (lf 139275) (lf 139275)) (node (lf 69823350956091) (lf 1103492970789290026) (lf 69823350956091) (lf 69823350956091)) (node (lf 109412288167125515646877738) (lf 765696604954247194) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441023)) (node (node (lf 12416393367) (lf 1144019866924957760) (lf 12416393367) (lf 12416393367)) (node (lf 48933166964805) (lf 7453115184498247565320) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007723) (lf 891803991590617126) (lf 1007723) (lf 1007723)) (lf 13422878792)) (node (node (lf 56628540137507) (lf 1117012562409242714) (lf 56628540137507) (lf 56628540137507)) (node (lf 1794259) (lf 666609713886167052) (lf 1794259) (lf 1794259)) (lf 3424537) (lf 981868288764755992))) (node (node (node (lf 11074117765) (lf 119858310889516) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 137998776516630) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 882786896731209748) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 3288473613) (lf 13422362682) (lf 3288473613) (lf 3288473613)) (node (lf 105565935550638) (lf 16845045808) (lf 105565935550638) (lf 105565935550638)) (node (lf 974931) (lf 999883785980543002) (lf 974931) (lf 974931)) (lf 327691)) (node (node (lf 6241345557) (lf 1117002666804592712) (lf 6241345557) (lf 6241345557)) (node (lf 99739700883462732043010058) (lf 6051225685288554807304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438225983) (lf 111063023042608) (lf 69826438225983) (lf 69826438225983)) (lf 15436177510)) (node (node (lf 26940786663433) (lf 1130493675550572552) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769369) (lf 6272586616372495335436) (lf 66526963769369) (lf 66526963769369)) (lf 3408169) (lf 12214255656))) (node (node (node (lf 40134926016521) (lf 9371981911925203976236) (lf 40134926016521) (lf 40134926016521)) (node (lf 101717107957911) (lf 1130496975964553252) (lf 101717107957911) (lf 101717107957911)) (node (lf 61029808365607) (lf 738672808166719510) (lf 61029808365607) (lf 61029808365607)) (lf 3391851)) (node (node (lf 7748434236364146507923) (lf 1035947767908483130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 1130512370872401982) (lf 5033746499) (lf 5033746499)) (node (lf 2056371) (lf 891802890870849572) (lf 2056371) (lf 2056371)) (lf 94567060553772)) (node (node (lf 2617548835) (lf 1117004865827848268) (lf 2617548835) (lf 2617548835)) (node (lf 13758980237) (lf 7231871349203642138632) (lf 13758980237) (lf 13758980237)) (node (lf 3260675) (lf 108863999901766) (lf 3260675) (lf 3260675)) (lf 1035951068658057312)) (node (node (lf 94569476931722) (lf 1130525561388253192) (lf 94569476931722) (lf 94569476931722)) (node (lf 104576584825608357357961290) (lf 765688908372852748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424565) (lf 105560230330408)))) (node (node (node (node (lf 1335429) (lf 1144034160575987752) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1103473178103300116) (lf 3288719399) (lf 3288719399)) (node (lf 15101305037) (lf 828747003763834900) (lf 15101305037) (lf 15101305037)) (lf 3440961)) (node (node (lf 1400971) (lf 918834386655871030) (lf 1400971) (lf 1400971)) (node (lf 136351858475160) (lf 1103489671985922086) (lf 136351858475160) (lf 136351858475160)) (node (lf 2040009) (lf 999881586957287446) (lf 2040009) (lf 2040009)) (lf 3187075)) (node (node (lf 12282159251) (lf 139650862661696) (lf 12282159251) (lf 12282159251)) (node (lf 56629748359235) (lf 138002265997386) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023655) (lf 91265371078694) (lf 2023655) (lf 2023655)) (lf 123154362794042)) (node (node (lf 6778331173) (lf 16643981418) (lf 6778331173) (lf 6778331173)) (node (lf 1695949) (lf 101164197462024) (lf 1695949) (lf 1695949)) (lf 3211535) (lf 8412580072309605793816))) (node (node (node (lf 4630585349) (lf 1116987273641410604) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 137998642298900) (lf 35737416572945) (lf 35737416572945)) (node (lf 17114587343) (lf 7231889370199221420052) (lf 17114587343) (lf 17114587343)) (lf 3277139)) (node (node (lf 385035) (lf 1026920777712959542) (lf 385035) (lf 385035)) (node (lf 34638576148527) (lf 1130525563669954602) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315742765) (lf 855785094605422618) (lf 7315742765) (lf 7315742765)) (lf 1138695)) (node (node (lf 12416393353) (lf 918844282260521032) (lf 12416393353) (lf 12416393353)) (node (lf 13490512069) (lf 6124985639985762959368) (lf 13490512069) (lf 13490512069)) (node (lf 2056411) (lf 101166478655530) (lf 2056411) (lf 2056411)) (lf 13691347020)) (node (node (lf 88859811120682653817520134) (lf 9371981942711529554020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14967005383) (lf 7305577262904345001996) (lf 14967005383) (lf 14967005383)) (lf 3375389) (lf 94561892663336))) (node (node (node (lf 13221798021) (lf 11543593004) (lf 13221798021) (lf 13221798021)) (node (lf 20669939732) (lf 1130496975293464602) (lf 20669939732) (lf 20669939732)) (node (lf 15369789603) (lf 909808494495481876) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 1812111379) (lf 13690830906) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 16845226032) (lf 1581121) (lf 1581121)) (node (lf 811059) (lf 7453232293481722200100) (lf 811059) (lf 811059)) (lf 126450682626059)) (node (node (lf 4228112411) (lf 125358016593996) (lf 4228112411) (lf 4228112411)) (node (lf 120410416455883) (lf 7305604282303086018568) (lf 120410416455883) (lf 120410416455883)) (node (lf 14093884496544365527102) (lf 104459510726704) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 16644104312)) (node (node (lf 1333091880732491784) (lf 134699301601288) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1549304248486395928) (lf 6125057699778824273932) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3244331) (lf 1116992771199516712))) (node (node (node (lf 79791760605864921497911300) (lf 864791188308705334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107859607) (lf 138001058660388) (lf 101717107859607) (lf 101717107859607)) (node (lf 13208400242012121219142) (lf 747680007421476886) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 204821) (lf 125351439925306) (lf 204821) (lf 204821)) (node (lf 13624729795) (lf 138001460691006) (lf 13624729795) (lf 13624729795)) (node (lf 9224480056518695862450) (lf 909828290805055524) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064886734902)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (node (lf 14832738445) (lf 765686706665242632) (lf 14832738445) (lf 14832738445)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935)) (lf 1144037459110920203)) (node (node (lf 26941055131661) (lf 1130484879725854732) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066907) (lf 909804095509233676) (lf 122610245066907) (lf 122610245066907)) (lf 3408183) (lf 109958276907048))))) (node (node (node (node (node (lf 548869) (lf 15033172008) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 134702523580428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9224362949183415074970) (lf 101164465717260) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440955)) (node (node (lf 900803497552822404) (lf 1116992771199549494) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925158) (lf 1103503965503078436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781959) (lf 909809593067372566) (lf 16577781959) (lf 16577781959)) (lf 3391859)) (node (node (lf 10000416900) (lf 136347495776314) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 134703328460868) (lf 1613893) (lf 1613893)) (node (lf 8121147495) (lf 882795692824231972) (lf 8121147495) (lf 8121147495)) (lf 1026920777309929483)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 765686709349597192) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 8191246189211708604484) (lf 3178761) (lf 3178761)) (lf 864774695634141208))) (node (node (node (lf 1204363) (lf 139646433312808) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 1103486372243030036) (lf 7449468971) (lf 7449468971)) (node (lf 12913153249393756454942) (lf 738671705970737172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293509)) (node (node (lf 81000834017446539126980612) (lf 126456051843126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104751532957909018) (lf 137999850078246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930565173291) (lf 828752501724708890) (lf 59930565173291) (lf 59930565173291)) (lf 3441021)) (node (node (lf 48929945346057) (lf 9150566950839874437184) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 16845226072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 25233924214) (lf 101166210547750) (lf 25233924214) (lf 25233924214)) (lf 139647037456442)) (node (node (lf 125355869642914) (lf 9150593986731289870426) (lf 125355869642914) (lf 125355869642914)) (node (lf 1843405) (lf 999873890375893000) (lf 1843405) (lf 1843405)) (lf 3162391) (lf 123155503644696))) (node (node (node (lf 4630683653) (lf 900814490588217388) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681310224) (lf 137998776008726) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 193520556818524) (lf 909808493555744788) (lf 193520556818524) (lf 193520556818524)) (lf 3391835)) (node (node (lf 1433739) (lf 9372062982216054931510) (lf 1433739) (lf 1433739)) (node (lf 96111964126363120197550110) (lf 138001460478000) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826438324303) (lf 7453340374375221149722) (lf 69826438324303) (lf 69826438324303)) (lf 94567060045864)) (node (node (lf 85232590957989897410068490) (lf 136352864600136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495625) (lf 8191020976244990836744) (lf 13490495625) (lf 13490495625)) (node (lf 2056381) (lf 7453340383171314171946) (lf 2056381) (lf 2056381)) (lf 14630469643)) (node (node (lf 819750800901554310) (lf 1130480481410842632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122059885166742) (lf 6051207673089068548108) (lf 122059885166742) (lf 122059885166742)) (lf 3195173) (lf 1008900880973791272))) (node (node (node (lf 319495) (lf 981879283881033772) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 1130512368456482842) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603340847750594596) (lf 693636811892932630) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3457381)) (node (node (lf 12013707411) (lf 15301640250) (lf 12013707411) (lf 12013707411)) (node (lf 12953575609) (lf 134703731900490) (lf 12953575609) (lf 12953575609)) (node (lf 2007219) (lf 7305676355290286866468) (lf 2007219) (lf 2007219)) (lf 139646432772107)) (node (node (lf 15101075609) (lf 8412697194487219961932) (lf 15101075609) (lf 15101075609)) (node (lf 981896882577490058) (lf 828752500516749320) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140204511576254) (lf 111056580591664) (lf 140204511576254) (lf 140204511576254)) (lf 17046790270)) (node (node (lf 90067113590792198824411146) (lf 1130507969201946632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51133398278219) (lf 738667310608580620) (lf 51133398278219) (lf 51133398278219)) (lf 3522861) (lf 126450682773544)))) (node (node (node (node (lf 286739) (lf 16643981352) (lf 286739) (lf 286739)) (node (lf 103365704237220) (lf 1130514566540247052) (lf 103365704237220) (lf 103365704237220)) (node (lf 6241869901) (lf 7453376395475658784780) (lf 6241869901) (lf 6241869901)) (lf 3211583)) (node (node (lf 1138699) (lf 864791191127326774) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 134701314867238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711999717) (lf 7453340372176197894166) (lf 16711999717) (lf 16711999717)) (lf 3375481)) (node (node (lf 84022336846697872777953286) (lf 112163071557696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953940561512599404548) (lf 138001863524420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798647) (lf 90167336173604) (lf 7986798647) (lf 7986798647)) (lf 1116992772475125814)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 909801896485978120) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 999910174259609674) (lf 3293449) (lf 3293449)) (lf 94568200896536))) (node (node (node (lf 1597587) (lf 8043600165833586163756) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 1130511268542185492) (lf 11745452199) (lf 11745452199)) (node (lf 140202833862875) (lf 747678905225494548) (lf 140202833862875) (lf 140202833862875)) (lf 3260743)) (node (node (lf 918828891447050372) (lf 8265123229802647207990) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12886450348) (lf 138001058709546) (lf 12886450348) (lf 12886450348)) (node (lf 61030076604459) (lf 747682206444732442) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 84122774184073) (lf 9150611986836148224064) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503843527) (lf 6124949611188743929864) (lf 15503843527) (lf 15503843527)) (node (lf 136905708437688) (lf 855775194571587622) (lf 136905708437688) (lf 136905708437688)) (lf 12886040640)) (node (node (lf 1368103) (lf 9371972930014716657754) (lf 1368103) (lf 1368103)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (lf 3293463) (lf 136349643374616))) (node (node (node (lf 11074084997) (lf 8412634126500250615852) (lf 11074084997) (lf 11074084997)) (node (lf 417811) (lf 1130514567211335702) (lf 417811) (lf 417811)) (node (lf 1843423) (lf 101165002588180) (lf 1843423) (lf 1843423)) (lf 3244383)) (node (node (lf 1695919) (lf 1026926274868150330) (lf 1695919) (lf 1695919)) (node (lf 140200686117047) (lf 134703730999344) (lf 140200686117047) (lf 140200686117047)) (node (lf 13503584176538181550126) (lf 7453376403172240179226) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9328607272)) (node (node (lf 119857170497674) (lf 9371927884122838220872) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979623499) (lf 675614714117668872) (lf 58829979623499) (lf 58829979623499)) (node (lf 137455329837244) (lf 891806190613872682) (lf 137455329837244) (lf 137455329837244)) (lf 15301927012)) (node (node (lf 8486322024707295297670) (lf 1130485978969063432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108007568218308758) (lf 7453160222693544607756) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711) (lf 1116987273641295912))) (node (node (node (lf 1368199) (lf 1026915280154820652) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578646) (lf 137999044952090) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369543845) (lf 828752501456273430) (lf 15369543845) (lf 15369543845)) (lf 3424615)) (node (node (lf 14161207443) (lf 17046683706) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 16443179118) (lf 4765294659) (lf 4765294659)) (node (lf 2023603) (lf 101166076002340) (lf 2023603) (lf 2023603)) (lf 918828891312324652)) (node (node (lf 1835200) (lf 9150611993433217990732) (lf 1835200) (lf 1835200)) (node (lf 59928551661581) (lf 738665111585325064) (lf 59928551661581) (lf 59928551661581)) (node (lf 3219847) (lf 104465953390654) (lf 3219847) (lf 3219847)) (lf 1144034160575987719)) (node (node (lf 783720904639398026) (lf 1103492968507588616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232909905947) (lf 8191102043237306908684) (lf 52232909905947) (lf 52232909905947)) (lf 3309873) (lf 12885426216)))) (node (node (node (node (lf 1106053) (lf 1035947767908483112) (lf 1106053) (lf 1106053)) (node (lf 103365704188044) (lf 137998105427980) (lf 103365704188044) (lf 103365704188044)) (node (lf 761933) (lf 76973196640268) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 614411) (lf 8043699250522946633782) (lf 614411) (lf 614411)) (node (lf 136902151184537) (lf 138001058676774) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711999689) (lf 882787996242837526) (lf 16711999689) (lf 16711999689)) (lf 3473785)) (node (node (lf 10256632915856606773254) (lf 126456722931776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1026930679425286276) (lf 1130525565549002822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114783975) (lf 101166210220070) (lf 17114783975) (lf 17114783975)) (lf 1138746)) (node (node (lf 3020234789) (lf 15435907174) (lf 3020234789) (lf 3020234789)) (node (lf 13893198023) (lf 891813890416492552) (lf 13893198023) (lf 13893198023)) (lf 3244301) (lf 83569997725720))) (node (node (node (lf 872488965) (lf 981879282807029804) (lf 872488965) (lf 872488965)) (node (lf 35737416622121) (lf 1130514567077117972) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070927) (lf 7453232284685629177876) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 253969) (lf 9150566945342316298294) (lf 253969) (lf 253969)) (node (lf 35738356211743) (lf 1130514568553513002) (lf 35738356211743) (lf 35738356211743)) (node (lf 109412288176132714901618730) (lf 891797393312710682) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506559)) (node (node (lf 101715094462601) (lf 9372062987713613070400) (lf 101715094462601) (lf 101715094462601)) (node (lf 40136939708425) (lf 630578720528236552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007707) (lf 909818390100131878) (lf 1007707) (lf 1007707)) (lf 13422911560)) (node (node (lf 56628540203047) (lf 1144034160576118874) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 828743704692031500) (lf 1728707) (lf 1728707)) (lf 3490073) (lf 1116976278525526040))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (node (lf 100067571941522) (lf 1130493676758532122) (lf 100067571941522) (lf 100067571941522)) (node (lf 7181492323) (lf 882786898207604756) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 3288473609) (lf 109958276907066) (lf 3288473609) (lf 3288473609)) (node (lf 139650863194294) (lf 134705073340464) (lf 139650863194294) (lf 139650863194294)) (node (lf 974899) (lf 6272640672762163413028) (lf 974899) (lf 974899)) (lf 1138728)) (node (node (lf 156136825372692) (lf 9372062992111659581512) (lf 156136825372692) (lf 156136825372692)) (node (lf 99740291179273090748661770) (lf 6125012661583527231496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 14093884496544902529118) (lf 12348751920) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1106026)) (node (node (lf 26940786647049) (lf 1103473177297993736) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526426767385) (lf 693631311650439180) (lf 66526426767385) (lf 66526426767385)) (lf 3457321) (lf 981884780365135912))) (node (node (node (lf 40134926082057) (lf 1116987273641803820) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091751) (lf 134701180649508) (lf 105015777091751) (lf 105015777091751)) (node (lf 65428391780423) (lf 828753600967917590) (lf 65428391780423) (lf 65428391780423)) (lf 3441003)) (node (node (lf 1220629) (lf 119853881704506) (lf 1220629) (lf 1220629)) (node (lf 5570617411) (lf 1103492972131467326) (lf 5570617411) (lf 5570617411)) (node (lf 1859795) (lf 909817289648767012) (lf 1859795) (lf 1859795)) (lf 94567328989228)) (node (node (lf 2885984291) (lf 1144026463994724428) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 7305658325498614562824) (lf 121509793849485) (lf 121509793849485)) (node (lf 3293443) (lf 111063023157322) (lf 3293443) (lf 3293443)) (lf 123152416636939)) (node (node (lf 95668988559498) (lf 134699302109192) (lf 95668988559498) (lf 95668988559498)) (node (lf 104576584825608357357961242) (lf 101164465389580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473717) (lf 1116998268757737512)))) (node (node (node (node (lf 1597573) (lf 1026943867054456872) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1130496974890811412) (lf 4228259887) (lf 4228259887)) (node (lf 123160135155916) (lf 7453178241490100633620) (lf 123160135155916) (lf 123160135155916)) (lf 3522881)) (node (node (lf 1663115) (lf 9150503894947532996662) (lf 1663115) (lf 1663115)) (node (lf 136352328261784) (lf 1130512369261789222) (lf 136352328261784) (lf 136352328261784)) (node (lf 136354878750920) (lf 82470754779158) (lf 136354878750920) (lf 136354878750920)) (lf 3219847)) (node (node (lf 819738705199775878) (lf 8265123235300205346880) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 56630151012419) (lf 1130525565817438282) (lf 56630151012419) (lf 56630151012419)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943)) (lf 125351036928011)) (node (node (lf 6778363941) (lf 17046683754) (lf 6778363941) (lf 6778363941)) (node (lf 1695945) (lf 7453340364479616499720) (lf 1695945) (lf 1695945)) (lf 3244303) (lf 864774698452910104))) (node (node (node (lf 1409392645) (lf 1144008871808286764) (lf 1409392645) (lf 1409392645)) (node (lf 91880723694654925561987088) (lf 1130488178931875862) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1144037465621479630) (lf 7453250299084138692628) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342675)) (node (node (lf 647179) (lf 9371972910223507357750) (lf 647179) (lf 647179)) (node (lf 34638576148511) (lf 138000118693930) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693645) (lf 882806692369694746) (lf 7315693645) (lf 7315693645)) (lf 10201653272)) (node (node (lf 828746454143238280) (lf 119860189937736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490512069) (lf 666607514862911496) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 909820588183650346) (lf 1007725) (lf 1007725)) (lf 1008918476045942860)) (node (node (lf 88859811120685952419553286) (lf 1117018059967381604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600663) (lf 7453151215494289850380) (lf 14161600663) (lf 14161600663)) (lf 3391773) (lf 900814488306286632))) (node (node (node (lf 7231862348606289805445) (lf 136350985551916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 20669825044) (lf 137999044444186) (lf 20669825044) (lf 20669825044)) (node (lf 15504007363) (lf 999880487445659668) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 5570207763) (lf 981896874993221690) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028272) (lf 134702926594110) (lf 175926223028272) (lf 175926223028272)) (node (lf 679987) (lf 747687704002871332) (lf 679987) (lf 679987)) (lf 7113867275)) (node (node (lf 6375596059) (lf 126457528238156) (lf 6375596059) (lf 6375596059)) (node (lf 120410282221763) (lf 7453178234893030866952) (lf 120410282221763) (lf 120410282221763)) (node (lf 140204310257855) (lf 891820483057057840) (lf 140204310257855) (lf 140204310257855)) (lf 16643981323)) (node (node (lf 1400875) (lf 137997836484616) (lf 1400875) (lf 1400875)) (node (lf 12691900407449987383320) (lf 828752500785184780) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260715) (lf 1144014369366392872))) (node (node (node (lf 79791760605869319544422404) (lf 12214288438) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015642841255) (lf 1103486373316771876) (lf 105015642841255) (lf 105015642841255)) (node (lf 13208400242012121219110) (lf 765694403246637078) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 83572884127876) (lf 1144039658134208570) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161600707) (lf 1130525565012131902) (lf 14161600707) (lf 14161600707)) (node (lf 2040053) (lf 101166076510244) (lf 2040053) (lf 2040053)) (lf 864791193341919286)) (node (node (lf 3422904355) (lf 14630600794) (lf 3422904355) (lf 3422904355)) (node (lf 121509793800333) (lf 828755799051681800) (lf 121509793800333) (lf 121509793800333)) (node (lf 3449251) (lf 882809986475393086) (lf 3449251) (lf 3449251)) (lf 125351439925259)) (node (node (lf 24741897609229) (lf 1130493675819008012) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245001371) (lf 76971719917580) (lf 122610245001371) (lf 122610245001371)) (lf 3424567) (lf 13690830888))))))
set_option maxRecDepth 524288 in
private def p24824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28266fb8b16860b0c1473e86c71d4e28245574a4981b203847228a5c94133aac0d683051d4e39f4119853b05b609841418a4914113ad603c8003021d3ace0278dc8949329240378eb102b6038403280d503fa089c04a8eb301a20e0c7514eb3813e1bdc2578ae89d63396c5304eaf8b2a3ab634f85ea9d573a9c5614ea9813e0e440684ea7846639ca752c68d0b553a76346859e860b08cc1828183013201bc29d82db01a20a0c0e484891d393a8e062859f1d4315cc2d581169d3b13cc2748395079d3a4e06285a3048a17be2bc85ee9d1f056c0af8a529cff001c1914de18126025452e43058466026473f806f035a151c29d84f509e6083c74982d905b60b7413b828301a2396c7478e4d01ea3a745578a4915862984113815b01260e0c04c84f309e2019472980d713c6012c1c88393015e37841bd83049d3f29740ad8a429d3b2b0c74e8a7c9c9b02647264e9d83f62aba748c69d0b4d3a3e29d823305b609dc748804b1d1d3a6e02580aa9ce301947384e998242021274bc0791c9f031472785869d2b08cc0378277038d3a4e00e8e918a8e08cc04c8e7f041e02aa747ca7d1586075c4f14e8d8a7607843f684c50fcd3a2e29d87cd0fa213143e54e7f830e07da19ec33d0629079613082dd1be106b60f281ad0a8e083c1188e7315e138ee10e80670a760314729859f05ba15cc16b85cd04c206e20f2ce3b1cb629bc73f81ad04122afc57882e71cbe29540ad81e48aff15fc2e44e3b9cfe2b7402a8e3b155607544fc8dcf15e138ee0378233030638ec0e34e8982b6043a743c23305153a162b585a7022137c611f8df103713a0e34e85c89d0301ac0424e7f835a39f62a38e7b8426085c04e82311ced39e610b8e77830a07da73ac69d0c5106b657881ad1ce714ec17382d89ce30384737c0c50b3e39a62b985ab022106b60d686c7157e031c56e81fb03fa2a2c50b8e6380aa02aa724c0e3023d38f62d6867d0b9d21ce08780790b4e15fe34e8586835b2bc456e81ad0afe14ec0d38a8b03a22aac439827705b521ce0d6857f04662aac56e81d1034e2a2a365c08706860f12363c09d1cc51b161ba836483cb079406c80e11c910796032853b05ae0b6413082190466045c55585af02f606e40f1c5790ba106b671e87cd0f7a1b2c7318abf03c607942bf88590972115436286c70d9214f43e2853b0fa206b427a84e9056221cc16b82d904c208cc555828b15ba06e42e685730b3e39a406280d501ae285c4fc8e6d827a39ae02580849cd314c472583510aba12c4733c6b30ceb1a9433a4e3d8f7a1b2c29e87c51caa38f2732c5d1018a15e42d14e558a7a3952731c23103e539866db8b28835b396c537815b14aa397c57841a7834e00740d64e5f8a7609e472ec2e705ad396e29e814d8136053272cc09b1ca9395e0bd81b89cab03ac0a84e53847e394606285e91c9f1a742cd4e4d80a602aa725c53d07160e1c71fcb191bee2c82439c2e715e1022e035808a8aff38fc24c857f10ed19be00f8031034915fe71f849b164e14ec424887b091a21cc28584571c961ad42bf866f08fa0ce419a89f9161e36e60288db89c9714ec43d853105621562724ce4514dd391e2ac85858d5e1614350c6a10a85391629e8e438136054271fc2b10a62368c71f4e4186360f2a71fc53b10c138f60a18a6e9b4714146d14e3b84ee2bc271cc5050a4d38de27984e90795180629082910236094c14445838b06180270ace150c05062e0c4818b09f938d620a84449c67046c1454e318a0a386a704ce090c0538be3488e2d8d4a17ca715c6930afe187416f4e1d8a86111c70e86a29c53196c22242938a2a13fc149852e8a5314142944e278b0a1862712c50d0ab5388e2c2861905c13886170826f1c3f18642fdc6b10bf53876352865a9c3714cc2ad4e198a12149a2fac5f505c215fc30e4e178d5e385635885f09c2709746eec5431bba17d2708c24b04b9383e12581b304d91a2634484e08c8b191435885bc972714ec28885628b6f2e4c5bf82a116b516062c085b69c1b192c330860a9c171ac43224e098d621a3a703c57f0bfe09ba702c5c11c071a542fa41ef846207ba700c6930d2a19726ffc50d057209b26fec01b005e0c4a6fdc3c1077a03d26fcc0e701fd370e17e8dc29bef027c1cb82fd06d137d607f802d035537ce1218df18b9237be34e85e89bdb14ec6f5c2ad0a9d37a6038851d0661379e0358139010d37963178de38cfa16b2243c3310906121c27e4de1819203340194ddf8a8619946eec6950d4d0f1e28e83c700e20e5c1984ddb813e27d41cc83689bb304ec07f4dd7826605a26eac4eb09ee0f226e9c423088d3746099816a9b9f01ac6e6c13d0109372e09d8108820304b407181009b9301ac1a580889b8f13fc288852e9b8b14ec4844dc3813e0e5c1b043cd879a13b41e34dc188a2153a6dfc9f107e227d2226c16b089a153a6d9c09f05f636ca6dec3931b7701c419e82f9066136e60358347011136de2278db5872a10fa6d9c37107220d826d8c50907aa14a21fac40f0a6e0d3c25d83f50a8619146d7c6b10d4136b629384671b571a44331c6a50cc536a620e854e9b4f14dc207834f07f5369620683f69b47149c2ac8da18d1e367e35886ae829703cc0a54d9d87a214aa6cdc5090a51366626b825a9b2f14e412882b3054936560c3822f039d) (q (ReplayFast.packedGroup 6 0x2747824e9583063a52787c13b053d3c360a98a0a8b2f3bac2cb4f0b81c2043a784c2a103cd3c0604a81e69dbf1a9476f4def84720b8a2adce5b0ab5372e2a3821694331acc302c6a50c09156e780855b143237bc52f855b143220340eb8a6114ae01646e545f38d221a942f98dc49e03156c50c813b14c129d609c8084910b016407f45998caa16622adc55b04c2203407b8ef1024229841488135027a28fc4e88a6b00ca00e47808a63110a058453a85a70d3a161c52f80d700f60ce419d8a6714ca12246de4f0184ee3c02783c6930c393c160c3822f03ed3c0e3488e389e0329640ea8a5e9de303f43d64eed866e29922adc53b11d6156c45482c1133d3b9e2938ed58a861a4435286a28baf1a0c2eb4ecd89d23ac627983c4829f026c0a74e8b849a180c12e4e279c5e09726f7c9d1118b01ac02680848c0717e4310869b1c71156e47586031c4e156c75882e7111d180e5708def1c4e156c447853b118a14c412682a70c061ac42f8868f04ba38e446182970f26049457e4e7383d239a673485dc9403280454846478d4a191a2adce730a1a094429882a70c0e183434a86210bfe1ae4137810b1d16156a739c53b133d389e40685310a760b7416b8def021639cc12882a70c06183435886210be21a3c35c8e191d9a389c12d819d09322702713c53104a20a9c30386950bfe180c35885f1101a389c6ff81d104b53b36298853b13863894745c4e909e63a2a739c53b118a0b7416b8def021613a42798e7311860b8430f86210d7238c4745c421079139ce4068531049a0a9c30186b10be2096c0ce84991179388e71186028d271a543494e5d8b4603126f7ca631caa292a6e2c24d04b924d616e89351cba37122ecc5d91bde08fa72fc17b1daa395a442ca5914c613d42748a3f051e099c44289358a76397c15982c11269397e29d88c5056a223a713cddb05be389c3014e5d85722212722c24d04b5053e072814e9bb7094416082a68d5f1ac43578e30835f06bc3e14a7d94ba12bc53441af860a06bc54b81d103aa29f475989e29b7f04cc04244259b7e27420a2c145084a29b2524c065157a29240b1811690f714ec13c82da835f06bc50048798a760a5c14a82d690cf01b443341af906606ba433c279023d20ce09e8ef28d93093477841af8d9202ec10e80670d8e14f429d81af10ce1f3441d887903aa27540a2842513b627440bd8e4503d200b400d802f01b203942ee81a91bb6272c346846f13e215c44f582f1008e00520d7c6c9035a1b1c72f8e73018e033c0d78e5b1d3d06be10e81af00ce14f427884e9095e20cc0ea8e8b08e621d62458df71d9920ce29e89cf13e2056c1b489d1005e3912364c1ad043a019c3638e5f1de6048441988750d92075409e813b139e276c4e5809502f6036c08785ad0cfa177c43d81e91dda3b9a53ac10f01c2036c50c487b80ce16842e780c509920702364cef3106606b410e81af00ce14f427884e91d161f34364848b098e37dc728813d1dcd21d629d82611cb921c634e85d8906706b4158853b0fa220fc0e8887110660b5c128829710f6142477448718a7621e441f8531052a21ec126825b0bf217c431086b10cd21a6c3018527054a134c28384a310ea119c246887093ff29d44ff8a029dff01ac1a5808c8ae714f455b8df7156515ae0338221018a167c2b985cd0b3615ac2f48efe9c77027411881f303ee07e40b98e3a9dff14ec72b826105ae0b741234efd80ce395c0df847b15653bee34685cc9df3035c06a89c69dcf035c77384af13e127560e881d513a929d610181fd14e93bce17381689dd71a342c54ee18a7a27c46fb89ec9d6f019c0ea8ee09403397c1828eb7140214f429d8a411dd6058c6db8aa89d6f023c049809514b23adc5464a0181ae27640358a009dd70c145208eeb035a3bcc110853b05ce0b5c1308ea29def01940884ef5895e2a8a779c53d07120e345518df7153d3a8e0328ea29403035c06a89d91cda2802775c0d901c23baa778c25b1c2a0a9a777c6b10c053bb606b80d50d8a271a775ce4514b1283629e809f1bee0d941ba8a0c9dd3096c717ce2f0a4d3b9e36380d701aa276c50182e700d604f40258087013202bc772c3a302e13b8e2ed8ead048527fe0fd89fe9bcf01346f34ee1807201e276fc5f304b53b76551847b1621165634f85949ca339441214edb8a7a2964534847b1bee299a6d7c4e10a8636bc34245858b0a156a76cc5851c613b4604b8ed100ce0f0455e853b02be3b640628e530b3e0b742b982d70b9a09840df4ed180da035c06a89db1da2280a76cc3c1157a0fc40af809700ce07e42b780c501ae03544ed8e7f140515be0fc809700ce14ec2ce859f0ade15cc31b85cd037e06ec130801305b60d54063836b014a02c45014ed7812a019c0bd8ebd1dab07a42e58ed38d3e176a768c13300960d0c0434e9d9d3a1732767c0671d793b3655189f11d7a035c6f94ecb8b361a742c94ec981aa3a6e10182429cff026474d46c587221b122d2c389071a2c422bec633018a15f42d245798b9217442b585790b0e18c473f4ec78b3e0312762c0c50b36167c2b585730b0e18b473fce7f00f93b0e346862c9d83019c0348a9e9d7f397c5764ebd82f606ea75dc47b1d711b1604c853d0d893ae617a83269d6f39141188eab805a07da753cad11bee2b3272ac09b1ca9) (ReplayFast.packedGroup 6 0x3aec56e4a479e82291c0d64df1819e03240fb81f302e607e46f8462980fa161c34e862906413a761ca8e9d1d623afc75d8b169d7f0e4c57a4ebb8a7a14ec150855511f53ac61c98b189d3b0e4c559487b80c621ea58bc53d162e2af45948df705423ce458f4531828a024c5948abd0a622c7c747c2f503012c760ae815f15fd2c360028078840b081455e4b099d3a0312580c2231cad2aee29e809d1e6e1daa553c62b15131a7c31b4365813e0d92524cf4d028d280603180c50b361a742c3807d000a3992192c38d0636018c52482ed05ea29cc76e8a01064929ce29e8a4f813e0da2524c38d00c60c84193833908f62a9a523c22104562a42520c339066e2c22500c339163905160a289018a7a14ec6db487b95660f0452180e10222049c55d472780c62a7c1e08a4101c204440938aa68c273cfc0fa45c980c63c8c56a8a47024e04522b5c09d0b361a742c3806303ee0614539803b03ae01f419c8aa684c70bd403180c50b3e1a34316826284cb08b4049815d00c603142cf868d0c5a2adc546856b15660f04132456b80c63aea23cc26710e511d610f82291521099652180e104ce3a8a0a2c53d04ca05146fb8b1708f217242988aff08ea3afc7474475965211d4113838d0126018c0bd847b0ad63992298c5c90126057429845c981a6293a298cb29044e14f46fb8b17071a027c03180c50b361a742c98ad90d8a0e442568a1488f30994594853d028a37dc58b838d013e024c55e8f05155208ac23d8479040a2bfc0ae853088f3099423c4531813e3c1455485310a7a37dc58b8ec50ad7075456c45318a7a37dc58b83371b662c320a2c265028a11e606b8ad882ff11ec480414584ca2ca458f838902fe2bfc1028abd095e051423ac305155105161328b29040a2af404981410a762b640ea88270ad605143f4420580c614ec04e8f0504621b1c55481f705b60b640fc822b02e6061413082dd1512074c0dc85c90d3a17a411f8ad882ff099459483890126018c0ae822d018a167434f85b90bb618dc1028f1102fe2af2102c26516520e24049815d00c608b4062859d0d3e176c5548205157a12bc150817b03d908161328aa916520e24049815d00c60fac1f98ad903aa0812131c47b064d081604e822d018a167c34685cd0a6239440fc81f502e6061473281b9151211e423a8263040a36ba256c1fd1e9209a21f7ca01152d0f960d68b00859716ac29d82db04c22924521887b155d0996274853d04ca37dc75842c980c62aac58c8add161e075401e833700f909a601b80a684cb0fc4725815f01262c841348727156e099457c82331eb23d5a132c3f10e4e2adc134821916420f941f78e4b02be024c03185310a760a842aa8909094612b456880d7018a168433e86130ca20b2c16482dd15d209947a5813502e211042144b05826a05a2393ce4b0126057c134821900c60fc456880d7018a166c34e8587018e3c1455181d5164208c457c85550b4611cc76e8dbd160a00f403e833b1639168e06285a30caa19fc267426987e22c841f283ef1c96057c04980631e6a2adc1138ecd0e4e2be47ac80c50b3a167c2d0869f0d1a19f42ed85cd0c260c141344727956e14ec15085550e521c9c0684ecd87263b3279ac3f11642392c0af80931eb23d5479a4f5981ae2b427abcaa315a207542b54269844e14ec551826915f20b6c1308f5684d32a8c0bd822702be024c29882a10aaa079c0f682cb097a12b41344f3580c6027478281f71546008c0188173030a08ac54180c503a600ec2cd8e650d3a11cc79a8edc9eaf018c72b81d515a13d5606680c907e22c84725815f0126018c29d8f0503ee2a8c0168173030a08ac54180c503a600ec2cd859f0d3a1a342c385cd00f206e40908261023e0b6c7a5826715f13d4e77585dc9ea3035c0698a0494ab29540624f4f813a07dc011809d01a13d36008832094ab167c775807c949f1b1450a4a4b94aa2c0407082a1028d154e5258a4f06a70d4c0c0417f88220a84298853b095e0fcc1a9890903d607b41ab855302fd3d2e52983f1149d38fe29e8e3e885715542154f4986d60d9251dca3b02a6285253ec55b14fa29ba0c0c4af06b505fe0c0817f098636ba1a9c22505420044009814706a607b2762c0631d893bb617682fb1dda0c82135c1fb107d099613582651b5d16962d28b19070a2c827a3c59b01893d16794821f15613d0e6f08a5d02f639927a0cf41045608b454d4f41955608a45804a0994122c7a79fc1f904853cd62c38f349e7b15541f8842a9e7714f429d8ab1156e15541f889b284d309a41318dae9e7312bc47b4e659cca06ea79bc4af15613cd6198833300f91a1e352868709c13cce0dc85d10caa16bc08b45998b321742793c53d0a763c9c798c2b3057223ea494c53d0a76222c49482c111993cbe03181d3007601e2796c2a1058d3cae77585ec9d0b3a142c34afd86762bf2794c22504362b1a439c0631d6a19542e881b9001e00144394eb580c6163c2d78eb49c970e3c7254e9d9d3a06fa793c53d0a7622e415a88809e4b19f43094f23958e099c5234935926a2342790c5a303ce3c7e32a85e094f329e45568e77813a39da78eca6f05422afa78dc101051d376602c8dd89e330614109486781c6219a319c6170c653b2e76580c49e2f0154104818503493c562ce80c49e272ab41508ac69e23))) (q (ReplayFast.packedGroup 6 0x13a4279856b0ae739542b7c151005e0da41cc83ce8ad711d41a6800700c629bc52f8a591db60e3406b81d5072229cc17d8a65066e28042bc800b0375098e2b58f4104c6396c0038a6f095a297c5348a6714b2025c1c4856f02c205141e08a3e8adf075406b809d000e018c062859b0b3e168434e868d0cfa161c2f485cd0ca215bc51f82670c0606e22b7c1d501ae027400383c114da15542b7802d0c2515be038809d000e018c2b78f2f00f2295c01a803d030a00cc17c8a648adf001c1e08a6d00e2018c090811f04c206e42148a6b000a0f4c03e426384c615ae7888e5b0959098e7a08e5b06361694003853d0a7629bc5348a5904c636dc0a24263812e001c52f80d704c5154e5268a3304ce048c43945319e523d1455644ad800e29f2165cabf08f62a32164ce750b0d0a8e04d8eab02a105160b0816514a6395453640078a7a051400380d705463d443628f59035a1724566839313622ab425782c910310a8e00380d7028a0a8c4808eb115b10b2603a834112950a8e0a2800701ae14f429d8f5112022b1c56e8aad01322b6478285551d7e2b3440e8007028a14f429d80750682253a102c1fd106d02ce7938928800f001c29e853b1c9602cc1c683891b6e14f450440b38a7a14ec7304007828a0a8c00381ad060a291c10280b300c601cc29e84f109d214ec3f1881d103213140f084af10ea205a102c007060a291c0d682a3028a024c0a080630a7a13c4274853b040a26c454681d5103a2064262881709160c6c2b98ed11d3e03142b78e50840b001c1828a47035a024c0318395059203140af8204859314ec00380cf05b6098416c82dd05460e4c1ca8305148e167c34682cb04ca15ac54f426580c607546f840078546051404980630a7a0d4c0038f111e8a03142ce869f0b72176c31b8265095a0b241f28af51bee2be455d84af03020d64009836b03d207e40fe80b114150b2674e8f4506a6024c29e82a111ee1c6c0a3800f01ba03840f381f903fa07ec50682c90aa63aec2578b1707822c42256c26506a6024c03182a3000e3c447a280c50b3a1a7c31b859b0d3a164c0a2853d0a620f947478af9013e1b141c884ad141514c613283530126018c15180071e223d14062859f0d1a18b42ce869f0bb616e40a2853d0a760a8447b88fb0e36051c008800f01ba079c0fc81fd03f60b242628326859328f450b8a8b00b202aa132c3530126018c15180071e223d1406285a10cfa19442cf868d0b562ac41328abf028a21ec2158b1684cb001c7888ab1157e0d4c049806305463d1406285a10cfa19442ce869f0c6e051429e853b1b6e10ac298400786a60a8c0a2809300c614f47a080c50b3616742cf869d0d3e1a342c385e90b72176c31b85cd0592001c1328af515360f946fb81d515f23af40c0847305e236f45794265828a077c74e8f4106a6024c29e82a111ee051c00781e703fa28341328ef5155509961a98093028a0a840a3800301b214f438c853b11f6018c0ea8e571d7a01e41308a790242047c525400785920d4c04980631e8203142cd869d0b0e0a8c0038af515362ac40ea82651b7a2bcc01e8afd00f9099604e847310f1001e16483530126018c7a080c50b4219f4328859f0d1a16ac0a2800715561c9c3da400785920d4c04980631e8203142cd869d0bd20a8c0a2853d0a760754132809d149211cc003881d14f314f426288f7056a091a003c2a303aa024c03180c50b361a742c38e3f1632001c6de807d161e0cec59342658592051429e853b046a2afc2b98ab31d3a0d340388265162e15543b880d094930274062859b0d3a17a45848e6504c205cc79381f5064b07e411f42c986a6024c0318f41018a167c34685cd0b3a1a7c2ed85b90b361a742c382a306360c9416482a115360f940ea847b1d790b2627484f109160514049853d0a7623dc47d871b028e23d400780dd098a079c51e82c903f207f402d80ab142d0c967a083530546024c031832515362ac41f281d5013a11ec43cce650c0705cc0fa81f91ca10c961a9809300c63d04062859f0d1a18b4151860315562a342b583248f6b10ac554456b819e15aa301c14509d213c418d848b06a6024c0318f41018a167c34685cd0b361a742f482a303aa180c04e8e51048e07e479381f504c205cc0dc4603863614f429d8abf1dfa11ec47a82c113650d4e4808b1c8547051429e853b06a62b741828a910b922b341f7839313622ab425788f7136e206415181d315860d044a580770f6a21e44da860304b526c61188f4e8b930c145488add0a8e14f427884e9063611ec24589b111ea205c0e985c903be12bc0f08ad110ca1b1410945c9955a08c453c4353828a024c0318ac702ba2b7411680c50b3a167c2d0869f0d1a19f42dc85db0c6e16ac3288a49159a0fbc2e48f1106a62ab22e4cac715ba05740a28a910b9210ac56c4a49958e0574049806315ba08b4062859f0d1a18b40a28ea71e222ab4524833915a93a9e56e8ebf072a0c921f7c53d1d4d02ce0ea83ee800f024c03180c50b3a1a7c31b8145006a001c002803706aa3b3450b836b03f202ca766c09300c603142cf868d0b9a05140ea8e530372098479345c98782172275fc31b09d213c4245853d0a762b1c5488add15b2155423d89b29493024c0318f29018a167c346862d0b3a1a7c2dc81df028a3c4c5244eb1958e) (q (ReplayFast.packedGroup 6 0x35c212c87307e7049c6a843ef887e0ed42034369812608a41338c8716a2320c5e781d501ae0a840bd81fd1dc607b2135c54d05d507966aa81d5173105166928267191504be026812e810b396c0424087800e278a042c0871e2229f40a28ae1028a021c00389e700de04f4042804d00963c34514414584d613d4274836907de07946eb8289028a2bc21f7c36904d6021c788853102ba3784037854705ba0bac09e808d010a007400d804d00960fac1f982611e5a185432a85bb07de28dc0a98a0e87df14f429d8db707dd0fce037829d092e072a1f7c15d14760fc475d8a4a87d701bc13e811e86d3021c78880070a7a14ec4fc8db7084909ae0438f1100de2abc00389db027a09ac0424145828a2ba2135c04d0096287c0a98a028477060c0d5420586560f2a0a8c0c50b4219f43288426810f021c53e8a61000e05444e841e5827a05a2043c53d0a76021c57c8db715362bfc1f88ae1158e001c4f384ad150207440a88ac71502151c29e8ab1041e07ec3e2417f80d6013c04440878a7a14ec6db8086828b0a841b440b387e60fac6d74087800e021c4f88b21163e1554059815115d102ce00389f103ca12b45744087810e001c0a280b313ea2bb40a8c06b013a04f4256817f010902ce27a84e907e20fbc0598b05051d05160a8808704d614f42128145157a0a84257823b04090516043826b07e23aec1f781451519109600389db084a3aec4fa415195b215bc1f8815107dd09ae23a815d000e27e456e8aab1652019c72583f107de02cc09e84ad04c22a2c0ba81d102e206e422085d10caa194c213408788ea057404980070a8e0b74175808713e22a8c5688b1f00d612b40338e4b150607442b98e6d141d07965418ad10a8e14ec55b820f054209aa043c54705d6001c29e853b010e07942a989d9155201ac1f885550ede39b4215455383ca0544033842b0ad6001c21289f50aaa14f429d881d1e2e2752215c38902a2027423a815d0126151c2a980cb085604f4256821703ea0074042457384060354729442b800e10944fa8ef9018a168433e8651085507960a882dd08ea0574049800713f22ca4035813d095a392c0f28e6b142d079654580d5040615ca0a8c09d000e277c09e84ad02a205fe00e804b1b9607d20a8c0071d02277a043c54705d6001c2b78593028a27645468aa9040a021c75d41458ade164c1c484f509d205140a8828f0ad607920a8c389028a026411a853d00da03440a8817f054212bc11dc08711ed05461c98150828b019c2b7847502ba024c11d8205140603540a280c48b27001c2a3853d13f22afc78e8b29095a0fc41078a8b03f620da2b7c56f155915ce5558a8b00ce07447294553813a151c73c81f2847708ec102856e8477151c10984f509d20a3c003853d13b62ab45468abd14860fc413383ef105e12b44ff41e78096030624a8088810f012c2b782a10a7a14ec6db847502ba024c2a383f11552019c060869f0b3a172c3078553018a15cc043823b047a2bb472b84ad0572083c41f408780d60a8429e853b1b6e05744688f2d069e079c46481331dca021a2b9c06b0a7a14ec6db854709d213cc175813d0d95154e1a888ea8183024c2dc85db07ca0302102c2a108ea057404985470a7a084c102855303fa035441b86eb10760fc41a88aa9018a05ec7904205800e14f42128205138d15be150853d0a7636dc56c83f111c515ae0258dce8ab716840624137826e02122a9c547042614f45028a1507e220dc4ff83ef095b013c6e743ef8a8e13d4274828705d602ca1f2c1f91cfd0da6257893483cb001c29e853b13b2273c4fc842513ea099c0f2415182a22af2165c133023d09961ca80d084c73b2c05341e787e23d2c1338aa883cb155445c417f800e14f427884e913b2279c4f889f9054212bc47b84250782122c0bf89ec828f047c00d8dbe828b2adc55f8389151a019c2cf85a10d1a19f43168651028a051c55e4145956e2afc1c4814514b9054655f84f109d22acc24582cb1e7504be0978084828f0f0455982f505960c9a0a2cf3d156103060f3800f02f6051c55183f11551001e00383050289001e72d81e5013e054405b80c1028a001c29e853b14b2297c1318a5d04620b6416d81f705ba0984018826506d1098e0038a5f14b2075429e81e51bee0d340a2855b09e213a40d6848b1db63a343e586c51cf9079672d8151016e03040a2800700c614ec52c8a5f03aa12b404e86c7046207dc0fc82d905b605cc0f241519cb6051413183e51cb6054429e8df7028a001c03184f109d229645338a5f03aa08740d6848b071a11ec7a186dd1c75054672d814502a20f9629d823305b609dc0038a6082a30544131ce5b01ae001c52f41519cb60514158800714be29a452c815107120f920a8c1d5000e29a404b81451c7612b20a2c007028a396c5314145800e14f429d826302a23c4429883ef028a0e64227843e87df14f46fb809f000e13a427983ef0ae6299a1f7c53d1bee027c27484f30aa615bc003806307dd154e00380631caa0fbe52f8de114de035c1c680c50b3e1a3431683911dda29ca0a8c53d04c637dc003806302a202dc0618145073229cc71b82ed05f639545328a5f14ce2964520803d03aa18a20a8c4750a7a098c6fb809f069a001c2b583ef14ce2a7c06b8e5502a2075407285528ad7098c29e8df7013e) (ReplayFast.packedGroup 6 0x1aac2a1468b8d46150a342c6a90a8518fe353854289c31a2c270463d8d0a13821d9c63f076515ee31e83b2802b15ec00a45778aee00522bac575002915c62b880148adb15b400a45698ad2005238dc2a102ba08941634719846207da375c06716011b7607080651d111b2e0258e808ca701ac6df41ef813a07ba31bc0591bf10d8604f8360815f026405741c780de071a1b1c09f06c50d9e04f8366839f01bc0e741cb80de072a0e4c06f0391073603781cc83ef02740fb41f1813a07c20f9c09d03e507d604e81f48acf14ec2b345638a76158a2b0c53b0ac1159629d8564880714f420144058a7a1012203c53d080d100629e8400866301c4198411f80da047a046c06b011902b604c80ac8157026405540b1813202c2238c50108e1022603580888a5f13fc297414b8136052a0a4c09b0291102629e84088c5b001c770460f8262219a2f2c06f1b29176e00389f88bb3001c4fa45cd800e27c22d3c00713d9167600389ea8b17001c4ef4325800e276a18fc00713b10c7600389ca828f001c4e34111800e2742062c111018a051a15bc5d903d1051e66385d118a2051c0a98c0c828f051c09a8d6c828f2bdc2f240c58222051c19280c519722ff42d38d5501f301b409a811e818b03146598bf30ba2054c61f40c58ba2087c0368095018a307c6568b5f17b600e4033817b01ae07540fe81e90bba176c346869f0b1617342f586031cae08fc09080f9056e047c017831c818b02542e8821f00da0a8430a817b03da177434680c5023e048409a860e818b087c04a82a102f607b42ed869f0b3a177434685cd0b1615c4033815d005e036431480d703aa031475e838308e618b40a98039002a01f418f83330662303a316c47307062efc01b801500fa0c7c199833118b118a65a18153166918565f6861182a630da2e8c06d025a3922192c111064a355403681350ba10c9608883250c22184e09a8d428c232ad42f2c06d023e006c2e445e18bee1a0c2f24325812a087c0a38111064a05ec2f08121026a04b4307868d0bba07b41508cc28c1f162c5cc8c4d0c07035c75b45e180da174608f801b01c616e218ec17b00ce02542ee85db0d1a1a7c2b8858b0b9a167400a807d1d7a031418e833308e60e0c1988cce8b93026405581690b5a16ee156820e8b73026405680ab02d605a420e82ad0a9e3bc451a4325828e04445bc8cad064a166e09a8d24864b01b408f859b00362a8419281d70b710c9600d80d715420c940bb85b999ba16b604c80ad015605ac2d5c20d1b510c9600d82a1012a087c04c81ed0bb61a7c05585eb06490b2e03682ca8b4f038c0a98c46828f051c08845a583fa30120a3c06d0266051a2d0c1e90bb61a7c2f5823f0b370b740b4457383fa07ec5f241379a4a012c036813689eb3ab42ed4111822213d46968d5b198e351c2a9c553181a15cc681804f1b9e35b22b9c21d012605ec0fe81e90bb61a7c2f580d503a2090a2a9c06b009637346b644f589ea32e468d8d3f190e024c0ae82a101c2019c114817b04ce154a27ac21f09ea01342cd8cb31906057407082670b3e33a402785728b3f019c0ba81d11e65166e10f809502f614c46328bcf054207b42ed869f0bd6322c0fe80d5095a04f463981d1047e0b7414c453184ce05ec04a8067043e15bc5ed81fd03d2177434685cd1cae0744298804f195115be133816102f60254033821f054215ba026c06b195a2fb40a98c37009a29d227ac36909ea012c2b9cdcf1a8513d627a85728b27012c0358e988ae7012c298c06b1b9a330a27ac17b012a087c15081ed0bba1a342d5804b00d63a6427a856b191513d60ae806704ce3c2a1b4ccad009601ac74c8c7b01c201940ae8d150542087c734849682230da40888d2d1ab6331c6a38b9f191e13d40938d8289eb03840ad817b0126087403384e918a239340fc8e7289d303840ad814581ae019c7428eb682230da40a28d1b1a2a2de46568c7b054205740708063043e125c2ee868d0b56044224bc095013207b40f5817703f2398c66e442b89d2057406b80630542025410f8f0b0b4e16b42d5869d0cfa1a342c3842b0bbe18440f582391e5910ae03180951d6a19542f08b0d03d905161b48229085605141338c65190e2d446418093054205ec0f685dd0bb61a3434f858b0bd6035c24b82dd02d2048409d8eb71835125e06b81d5045208fc0fc8e4d1836326c0948eb688eb014c07f442b8452019c2158b5f197232cc63280d703aa02540bd81611cae21cc2e681230d1a307c2ee8e4d03f207a2215c22900ce024c0ae842b054205ec0f685dd0bb61a3434f85ab0b9a183c72b8f2d03ca0b7423a8c871e16048414c447582ba019c27a442b82ba08a42158d3e86d3125c23a83691a3634545bc8cad18f62fb410f80950542057407081fd03d6177434685ab00c6044608884e9824e34da1b4c26706d2319223ac49708ea125c049815d09d2346c68a8b7918f62fb410f82a100c603840fe853103d513a60ae809300ce08a42748d3f190e0a840bd856f81c2154e0f685319d421772274c22900ce057404984e9054205ec0f685dd0d1a16ac2e68e5709eb07545a880e1022d13a6114815d0857320c5c281d50855125e6968d5b198e351c5cf8c0d043a024c0bd81d501ae07f477181e888eb32b45af8cb917b632cc033822903aa02440fe8e5e8857)))) (q (q (ReplayFast.packedGroup 6 0x2e641f285a5826a3bdc5a843e585ce0a6209cc04b07ca379c09c80ad074605aa1f2c3e50b4a031238dc5190ac116960bd821b03d2177475280b70d9604cc09e8c4d1916037477b4497818a125c0bd821b0b4a2cd40fe81e90bba3a9477d81b904c218a42e88b510bbf056c0708ef68b4b0da431b84ad0b4a04cc60281fd02f6086c2ef45a5895a05ec04a816905ba169415b463782f615cc35545df83d217747528636892f031424b817b012a39340fc82b705ba05a409c813b173114b60bd821b03f6177a24bc0c50a5a125a36ec2f9067e0c5a364c055041a02aa24bc6c903f207ec24b8b6c8d9305ec355c21b0bbd14b61f2852c8ca71bac71e86dc8a5b03140bd821b03d21774752856b0096313406e86530a5a322a31bcc4d19160374296c15b1ded11b6237831684f71a3431b80ff08da03a427e827b0a5a0a7230ac21b012a08fc15b85ed000a3bac03c44e184da160c270461385f20c5a308c177007617a60f48f5300f1031602680c517da3494779813b0c21177e77181e88b93150c2dcc61f05c1109620e816e818b01345518aa1018a2de421281d719ba349417385ab80aa02ac05685ab02dd109669280c516f2035c0268aa31542109461b859f82761722212cef3026a109463d456f8a3214c62198560884b00e406e815b02460b1e03c828d8b0e3a4477b42858bf617c2062c56b1a49013604280c5009a0a141468cb91a7e2ff46ad817b02a6311c11282a104c205740f685df1e4a0b1c16e85dd1df606e41b481e5171e04ec0e98cf71e1e145402c86371e350da609c88c4851b0134146836903a207546748d43095a2e121b4c085018a01341468cb3050a2fcc1b48d430a62109406a8e830bd2087474d4531843a09840dc8175084b33a40a98531187d0da66a3815d04c204dc64180e106d22e140ea826101aa08740ae80e106d210945c245538b9e378c08b4369843a12b42cf8ce8851b013410e8285010a0314130817b06d20a345ed81fd03d2177477d81b903a207546548cc3095a2d7a146c17b043a0a342ee85df1df63c940dc81d103aa154c5cf8d03009e194a2a9c1d503a21c6c16e8dd716da0794314853181c637621b4c04d02f608741428085018a098409b8369198e2f6c63281fd0a6207a45af85dd03aa3bec375436982f6087414685dd1d4a3bec0dc81d506d2154c5cf436983aa07440ae856f06d22d422b7c4ad0ade31ca146c1ed03d20a840fe8c0c850b013404280c5050a0a345c782611a7e05ec6ad822519720a840f685dd1df606e40e98cf700aa355456780850c2604d42e485b88c27057469f82a1044a05ec0f685dd1d4a0da4643428d850a013404280c5051a32cc5c280d703aa087430a8613156a098404286ab02ea33a4358c0550b591aae55a85c9187e075410e81b903c6163c35586ad825235422e4c0530b911aae06b81d5156a01e401a85c88c2b351c0ae8261190621cc0908123187e11d412a859b8a420a3a146c04d050a0214062817b043a09841468b9f03aa1bac2e581e31da6163c0f481f91c9a314430181291b050a361308085051a166c0e881d516da07944f78055026a17222cdc17b043a1bac2e58ed303da07a415081f903f632a424bc05501550a360bd821d051a07545af8b510542057407081ed0bba10ae7528116851b05ec10e86eb0b96078c76981ed03d20a840fc8b5f18ca393406b81611d6a048c60f4285809602140628dcf0ca604de14284ef0519013604280c504c232b46968d151a360a84112815d026e2fb430a81fd01aa07ac2ee8ed31d4a17ac692804d16f20da463d80e31bb233740eb824286d3038408b41379a5a345468d8085018a098409b8b79195a10ac63d859b195a0574150822502d2125c16e85df1e4a0b1a09bcd2d1a3604dc1b442b784360ada131c09104c51aa60338e648d4f019c58445858a661612243c071090d15e60348578878f0f1c1e446a5812a3c220c0c09703011a7e1c38eb88d3b14cc76c46958a66368a346c0591be9079e03581e6818301ac0604269812209a2345c2231dad1a2629c86c88d0714e46ed46818a66389203ec06300f901e6031807880ff018c03f407b80c601ea040c063010112de29a84b6896b14d425a44b38a6a12ca258c53509610fe629b83f88373019c0dc40a78122029a0f4c09503d10c8e034832286af025c1ab432180d20c82193c069064d06f603381bc8383019c0e041bb80ce06ea0dfc067037d045e032811682270194089411580ca0452087c065021d0d5604b835486b3025c1ac41ed812a07b21adc09706b5155e2998556854b14e415243fb8a6e0fea1fbc53707ed19fe29b8da4855714e415542a98a720aa2153c539054d156629985588abb14cc2ae41eb812a07aa097c06d025d0fae09a83ea8cf71a5434445ff8d2a17fa2dac6950b69199634a86648cf31a9434545bf8d4a16fa2b8c68d0ae1198634e8f468ad31a742b446358d3a19ea310c69d0c69187e310861e8c1b188430645f98c4217e22f3c6210bcd171631085c48cbf198432f464b8cc2192a2e1c6610b8519ce34186788ce31a0c33846678d06199a31ec6b10c7919ae35886728c2f1ac433543b38c2e0eca33ec6170d01195e30b86568cab195433f457b8cfa15ea328c67d0ca1190e33e86428adb1a7c2b646258d3e18922e3c69f0b8d150e35685428d47) (q (ReplayFast.packedGroup 6 0x1bfc0a1816f09d21c4415a80f919791af60858a170e5d0b2e013811f02ce174438b87030e9a14241288143021628cc04d8027059603e408f8121013e026404782b105820af415f8a1507a21af43b385190aca0f045ad8cc317b23074660803901a601ec1c28e4e8b07160c34d4a35828628ce1538e070c0d1c2e25e870a9453027c04d8a1f876a101a50bc50904a20acc7104a158132026c5044a0f8cc619e426c8466941b144c2974a0b997a300c0a98c4a9413313c6628153180d28161178187039102be02b80ae940720243ff83090ff5063e25e81e10d423bbc152418d831a063c27e49ff830607221adc38505ea0c9c553835a93f30e2417a847b064d27d620d887893e3025c1c386608d5f1abc34749ef9b56149a4f3c06d13cd27b662084af18c127ae5e0812717550a6614c852e93cf01c41e649e387e20d524efc65f0d45276e25784cc93b3027411880d093ab019473749d180ba11bc0d544f5843608fc27a8f00939f086c0bb81fb03d1253e1cb894e939708c416a49c79c061872084c45308cd040e084801b0205253e17e83308633199433b43118622007c18c494b884610342224833897220ca154c2b5055124d629082889253092c15c826e92031a1433984b491ef148408d828891a3137c12e48c98a42046c1e448c59c02149245cc42307f121ee11882d890f30ed420148759e0e0b82433ceef0b7920fe29c86a1049a3bbc155483b849a0aaa419c097012a1b223e5ced50a491ed620a876f812602440ac47278c0e1a4c29246c988aa12d2358c23105b518c603386311d86078c763800b03751ab600d81a48d57106c203469f80ae02b2345c69f02b61a2a34fc69f18c6058c665469f82c205740b28c688d17057c0ae8c9285930c8c164807c8ca7019434f8de5022d18de28081aa8c5318546b2833b1abd185619b83391ac5184602580ac886f10dc1da840087fb03ac0a4414b87fa052a2f4c5190ac5043e0b08267021d14b606b81d5044605ec29645ad876a106421684008b5703940a445a18292053407984008b3f00ec03e42ff86020bfc27e45738ca210a22b5c393066113a628c84330ac9125e206863e84f701b406841e5819e0eaa070c44f02dd03161778320809b01346aa804d1a8601340f28cc280ff36441c78d8e809b013403f80c51a3632e45fe8833171e034c01b8153188e183c643815b04f603840938d6684f704ec5678ad103a633dc02c827a88570abc6e043f3849a0a92062c0c500fe01341f98cb317b605ec0fe80d510662d7c0ea86aa87e7031403f804d03ca2fcc4198b8508560fcc641860f0d5a30fa215c833170a075417380d50856320c13c8135053110ae01b80790b0e037674885de80ff01342b585cd01ba346c03f8b8e858f096c716861b05bd038607082c680ff32e456782e70856167c6438c47024600e403f81d30b5633da146ce3d038105166f1857480ff056c0708145051a01fa0a2c49700ae051224bc0ad06f605166b3833b1ac104e61c983aa81bb15ac2e6804d0272345455a8b8501ba167c61f40dd996603742158c8302b6048c0a2442b85ce2c1215bc20d0a9d06e677786a0827303142b5842b056e0484062856b02722d7c0dc813b1952184402a87b4885707540f28b5e856f3bcc02640c5818a32b20f2c0c5009a04e415b81d502f6086c274836903ca0b9c24b813b0c1e0a640f48b5104c217740ad80e1085513a62748c0502a63132274c8330c51125e0fe8573095a2cd215bc2b703a207947598cfc856f0b9c0ea81d11de604f45b685cd13de16aa09cc2b70272035c062817b043601342748497024204ec602852d83fa00dc2f4449782f6168424b8c050c1e2f3c0938c12892f05ec2d08c0505ce183c5e784970ca513a615b8139018a16b4090852d024204d430881fd177e13a45e7461182f6086c34581e908e6177477586108b5b013415b8139018a05ec2d08bbf0b5a098437581e30b1e180c602812304f22f3a2d6c0c502f604e402685a1056e0f9460245a181ae086c04a81fd0b4114b60bd821b180a31340fe86031ea607a215bc139018a013415b87270242035c0038ae70a5a1ac467e459385f20cc215bc0d7056e164c36485ad0c6e39340fc861505ba001c573876e8c6f0adc2d6859300aa05ec10d8c4d0c6e180a2d6c59300aa05ec10d813b0f96172c0f18ed30b1e07a42d681f906f602ba3e5c17b04363b3c23986110c6f161c43887b503d1184606b8603010216b462e83391b7a31622c9c1b919fa06e409d8135185213a463942b79de6164c15b45ad81ae180c03c803d18a5164e02a800715ce16b215bcef319fa06e606b821b03f6184209cc0c5009a04e42c98121056e035459a8c0502f6086c17384ad0ae607a42ee8efb03710ade090817b0436025431b8b3503fa0ada31bc1210c6e013c7404593827201342c98b990e4f048477945a58e360b5a0dcc1b9092f098414c42b783d20adc2ee82dd1df606e41308299173104e6026849701aa04e459a80d51066301209cc497018a013409c872700aa16943dac1f90155169602680c502721c9c05b817b043607a42ee8ea50b4a2e623b7cdc102dd16964f785cd05ce167c5a180dd0b4a1b246e081708e4f27bc2e6817b04362db40fd81e90bba3bec0dc82610e4e2d0c2cf8b988e4f086c5b681fb03d2177475280b701ba) (ReplayFast.packedGroup 6 0x3b3c2cc82688a5b0dc41bd83790a9e1bd462e80cb00462a840f8816b024231245e089ed0a5a310237ac06f185e2ec437a8aa1855a05ba37ac06f187230dc065802303e230b40fe84af0de92a7e19980cd019601c403780231536349c6ba8337075635cc1b58d7b06e20e34115847b1aee0bd426584af03ee351254dc171151511b6012801708d92a460108017020d282e2378a0a951b14142ab4a4b8a56292c34c4a8b87a21d722bec57d064d2a0e15a8e30950314ac25e8ed494fb0bd41aa4a7982b639c253ac0cd00d614ec29e843f0bb129be76f869094db067472245f38be614aa535c013000a0b22534c5871cea0c82533ca6719be075c68e4a6783a629960ea8cf894c7092c1634a5780e201bc0358b7709c3336c0eb8d1882e328344f38171052a1b4c52b849909c2298a3a7c49d0e6913862898a4d09260eb45c982b108721c043a8874f0e8a143c229824b0a6e1382531c51314c301c403683ca94af295c249875094bf07440e98b9094a71b3412d4a4d819a01c40368a4d087d05c6529817094bb07540948c2694b32d3c0928b3e94af06cc3804a53941a0a5c0b54a4d876a0f2a2a9c5530381041601080170209292e32f8e3494930ae434082df148f187c35c4a439c061972520c0fd0d7d1bce0cb819d0de528fe0ea81d319dd28ee00983269417005c01181aa8af315e40dd49df82b6057471047799c3e0b823b5c2ef066a0c823a4c1750e8308ac0dd473f8096022a391c48913fd195628d856289970d5c26586550c751c861db830309f910de11181c086bb106c1ae84368e23174c33e84ca8dfb21d4295466b8cd617c2376c0fd0f5119161fb864502b1145e28b85608d9f148427e46bb88aa119216dc52107910b561da8401129e0f3a150c521078909ae15c82e083632dcc69083371a4503066898d25095e34aa051c6c10542028c37686fd04de031c04c80190052071c367826b036206cc39180c1091a1c840d4819916ce2f7c0698c6f0136329c04f8cfd0d761bf4063808f04ce33ec16d815b0aa20b5467f426b8dda026404e8d1317d207f468b40a3814609ac3b0470385621bfe28b85628dcb0ac42b142bf84062fc2135c2a1141906e64ef844481471c0c37880a304d61d6c3a681b9082e0e9c39e41b983c212f4128818f03720b040a187670dfe1d22135c2a10de20afc128840b031e0ac413542bf8de2028c15082bf083a10643a0876b14750afe20582bf08361da40a1877904a212f438842bf85421cfc0528099013a282c5f842bd89861b92051c7030de20a8413784150a72027c04c808f013a026c51f86a30cf2197c3488db10eb6094420a81e1031e32c46408bf11a860afc15e80a31ce20e1c2234a3f897a1d6a51ec6790d2214aa51dc09f013200ac00c809b17b2330c1b68cbf07520c4a150c2a10d821bc251bc2b109d128d62848ee694671a44293473384ba1c262fc869b0a491bde25d86f6842b026400c809d005206ac10a46db88ce1b3633385f68d830ab42f3c099013a084a255c24b01fa0972150c2a10e2d081628e820485ab0e242d142a185420b5436b802903f200640d285e7018e00a40e38019013a335c67081d509562d8a2f3c0c70052071c04e85e70d822dc40eb8d108d83027451a45e78032373a255c49b01110b56150826f018e00a40e381f9003206a416a84ab0e110b560fc8029003206a406381c705aa1b34255c6db013a0b9c36042d58982027404f80c70052071c00c819919d2335c676875b0956119c33485e7040e07546e48b62854307e404c801900520b9c16a82a11466069439942d583f2006401482d4946b074c0e88b7c946707fc0fd8bf8945337747224a158a02153a505c1e10eb51e16292876d94521a4216ac76d034a0b523b6c099013607fc0fd8bd68e672f840fe8cf08db7065c0cf86da8e2307840dc46ff813e026c21784048df3026404e809b0286029416a8bd703f62f52372c4bd0e811b066728c6b04ce335a35ec0fd0d810b5604c809d01362f4c65181fd194909be0638099004e027408f871704de1bfc16a8a0b05b628d435e82970dca1db40a186890322065c10886f88d7b031c38b826f0dfe282c16d8a350a322834387876d04a210440a182a70c16192c35e84d507ee1c1621085608d7b1c5c37f826f141a1c3c12880c714160b6c51a86bd0ed9102601b807885ab1bfc1378717004e047c06382d50e0a04d45068251013e102430682a7028628543b6440981361ae4204876d028632f2204c09f01360ed451a84090f0a10843404705804e047c387813514191bfe38b82b10dfe1c5c013811f04de0ac4382870f058217a43c241b98a7206e41554705852e2832165c6850cce1192137c027059609bc158811f0e0a04d413547058e2e09bc15886ff8dfe13a40b746ff8e0a1c4415a86fe8e0b0acc160873284df031c38b82cb14160b6c13787048ed7050c3b54705849a28d4205810b0a7219e42a185fd0c1a0a9c0a18a330e0928d604f809b076a10e420446e98a7219e2137c717059615340858099013a1ba41288509042609bc2fe8e2d0c0a096c15282010de1282e2e8802701f2026404d8a0a94671424137418f8a72063a385c61b05c11ba62a68099013a1c2c10986e8945338b47224a158b5a05ba35ec10b14690b2e1658a290e910b2e0138717018e026c16582d50d7a))) (q (q (ReplayFast.packedGroup 6 0x11c424d831296bf105420b895a96bb01540564b5b882e258a5a8c417121d2d3e20b8960951712e4545496f897612e44b74b498a0e149a5a3c19d02112d0e1c88362966b06744064b2985fa0e5c1b145b98b721ae2593c4b90cf12c8679888a0963f067458ec53508aa12e458ccddf08cd29be1258a6e90cf1ee443387b4962f135470d48c5918a111257ccaf90c0d2c461568adc955f0ae455746c989721b22587c11b07992c3628682b90ab12c261818a4e960314741e24aff8a3a122a519c53508ae141c3438a3295fb0ad471c8e0907e52aa655486b495f31a4c2944af794de14aa57ac53315152bce349852a889319e431f86911c0611242934af18be2096a371c6e30d212bb61dc84fc95d313dc08e80f4937726ec21189b495cf007c0d54ae18656165256ec4ff0a9d2b5602c821695a338042954ac79076385472244b788ae131425b4aaf90ea366a554c6931c712a8631f8e031c212a2e33c8f028e6b001c39a4a6b8a221592533c0e5020d240629a84b908aa240252bc5330a0a1f2a505c29b15d51916208864489970e2426548b9876a2322329c1630ca501060208ac6881b103445c46a5844a1a920c0c389030109ce2068dd28313062413949f185721a02134c0d304d11bde26186f693db012c044457988f615e23dcc093012a20ea3a5c6930a4d1d060c181c68e1b0b3c32a46c38332130408446af803600bc18b427384e6072a30ac1830395169e06b85788aff15fc03c459989f60a2a2bcca6b0af110de0bd84368b2b14641da84390789138621c8878899f0164083446d88221e92212c7b900ee20a21bcc46100650d2627081d515a905c61cc83ff087d043e0288349011503366f581688197114c29386910cc61a1c29f8464804b11ec3a04007819a01bc036833301960094003810f067200e419b8c7d192e2abc5e88c8901a607540b883ab06d6327c23d8a0b18ea2b1c2cc874882e301b40038025021e0ce4559844f1939043e036806b0b4e2d4a053c1a508e1001e5508025021e16540658123014e05c4361846d02e20ccc19c833713da001c06683ab0a9e01bc212837905ce0a446998d7f04ce1c32236c2e902dd043e06585950246009419b833901b601bc23686151a66362c301821d071a11ec2c38e910c6a06a408786af099d11b6012859506720ccc037846d14ce1b4a2cac5950b4f2a843a5459580d601bc5bd80a7154211e41738ba102d6099c148870088f32a840b740a780d6032c07b806d014d0c5606d8ef68353058c77b4025819601b4012806b01ee029e09f8aa102d500960658479004a01c45578bfb00e200840a98149196d009623c80cb15162abc012406186e20c4a012c1a90666009400b831300c2282c52b406186e20dac06d812301ae00e403880790b0e1624748859514162aa410e810f014e302c03082e701c1029e0388023014e2b1c0fc81fd0b4e07bc673406180e201846088c0f02c627c20d4c0d7007201c4199806f00da005c0118c791932075409480790b12163c2ca85ef155e2f3418a836b014e07e410181a918e10c56036807100de31e410e8025002e0c542378243040631c2557c01706f602b22d3c07100da31c468080db021d11e654580cb00e22abc56882e705d201c403585a700de01b46e0816b024218a406b8add0676325469884791af92b7606b807100de01b464c8d351b0211e60ea821d08f12b46038806f00da18a45708c991a6a048c06d86030b0e3a440b7844f15a2363456e8cd095c301c4037806d02520cec64a8d3101b6180c2c38e9102de01c40368c95089e2b446c38ccd15bb057c77b4ad9856a1aba551c37d0a9d295e551807114ae2b560e98cf4951701c40358ba300d601c40108a8b15aa390c5ae4ad595161d140a18712951701c403683cd085a1d2e0b88a8b0e952b460108148959f12f43e54acd8a3a0f3a563c203014d2b0e21386570b6106a623781a8957f1a6c2954abd83c2365a55dc5f904bd2ade55b8b97067635c255bc339066a2e52065c0cb156710844f3400381ae075410e866113aa161c001807895630ba42a74aaf96260cec5814aad82f61aa2235c4c1033e097c366846a93db27b45834aab84463b3a554caa301ae01c40378cdb17d600ec10182690b2e01e2551c1d514ad11e60b084788d5f1abc71c4aa1889e279a54fc33517192a6e77d81ba952301c40368e3694eb38bc70849ed804a005c280831681972a44065444989ae09720f8c1f905ba0aba065c0710196316c2278449019601ac0388b4100de30d454d8c44819727b419c8337066629d40f8806b063a032a54dc1d50db129d64f68339089e317a4f6c44900d62d1c227806b00de2cf4038806d169211ec3ba851d091613dc1e5452d8a4a18f4347444980d6110429689ed08922d12525c62f1d86378c76380091ded1126220844893db110454d45b588aa12e423344498a5a05c4545806b0892197434985b5025627b409d8b9a93db367436146f589ee13ac1e5452d8a5a2a7c09d816a8dc738b412f452d82e214b4545806f00e230d462281d514961b8a296c33914ea0ccc19b80cb03e3009400b8501062e28aa065c0cd075614b40378c3318ae11ec115838d06d6032c01181f118a60bd426584af03ee30f20f8c06f1866310c0ea80d718ae08ac1b580cb00460dcc1ba854f17762a840f88c3d03fa) (ReplayFast.packedGroup 6 0x108c5464dbf858209441524db1823604fa63ec20301aa37ca2bcc38d0af11dce28781b30ee5155e2118d9f1c1631f42ab4a47948e09aa6d7c19d032e20c26d4c03b1b5136b619c8cf49b5707546a2423f9e5608fa27ec48509f936a60eb80788223396c0884da78b1a369632183d8806f00dc03d48d1872223426d1c251054d13d60bb81fb09e9061e0c3822f038d366600680130d512f4e032806704e105161388d9900ca051222fcbd309a6117a5e9cbd30a4d3666136827102c23bda6cac4fb09de0f226c6c78f07aa215a6c5c3b90795361e2088678937f105c57a49759c1a0fda142c50d0509169e10e85a692df25bc4df84bf12e936061328393078929560318a549aff12246dd4d7d82c60c526bdc38b0ed5027604e822f01a135c61c282f5064135b609a816a85cb0b942a7411782c6045a6b2c2ef066a0c321b0c39106ea02b400f83608ec71d8c30d4c4f989e11126b1c0d700f9358670281569abf27c452389289a8f0a6c6b7477b85661d5a3b1c6050eaf0934153475184a209b239cc51d0e721d444f3851908421d8c55484c50ead1dd6090816a8e73144c3ae471d8a3201c403683b508720f3a36cc6d90e3a1dec003849d0e711dce12882b304d91c76003873909361dcc6a387750a0e149c3488e2d14da1c726adc1df041d351e00384950e7112c625c84b098e714ec50a46bb89721aea020c0d5008119ae20c866a8a2b14546394a4b80ca292a52ec1d314b935162e7858d00f200140dd4a79812629e26a1c14307ed35060c88d3f83be084243ac8750a4d34b61268d1981fa1cca21ac4350ac1345616880d0938f271c4944d11885a340e4a283d113113406211868099fb01440454cfb8132027c1c04cf78236232427d893481eb13b427780f499e313e4275828899db0e441d54ccd999a22aa675c2551c85231e463893686cb0d940424b6d88ba2db262cc52118b133a609a83cc840f0784103466b885a21e2259c1e1198e19ac25941af8b1606bc0a34ce3849a1b3a47dc5370a7223ea5ffc4d71c350fce0ef83f295db147457642bf9a7a0afc6714bf59a8a355c0fe8c0697cf2f9c6a08bff03fe33e25f3cbe703f6080c5fa4be797ce07f467546cf856a0a9a202c2870b360a7a1f7c3b50d9d0d8e1f78404814f029c1b14ce5847207720d7c6c7035e07f41924ce1830a07d266dc0eb023d1ab601686ac974b34dc5d281d51acd332e66588e499af0d9c668c45b05f611c25b6c01d00622db2539ca730109333645183d1112517d62fa825a949b29344f34c978236329c49a8233039131761cd8330918f242c15988c692530ad4170428595760a144944b898a3e32fc27e4b67992e317251fcb8916ce28fc66c4ccb87a22352663c1971c8932fe1298cc6971332fc5c44cc784aa00ca661c395075533063d083d51281000e033800298bb234c1608890920f1ebc62e898a9207241c2628902997f075c0e88b72996f14841dc825509f9310e62189a09963046c46483cd076e0cc2653c5211c65328e08d8136993f0a8429084fb050d30f661e891a9713345c51f8b889933232c1608888992f0ae415a88868d6b17fc35a4c958eda38e263ccc7916192aa65548a8c992721141eb878e991f25141eb87ac985b067c61644b188aa12c2645c533190f14d44cf4c838866145a62bcc570d4130e652385588b730ae42dc8b0c92c72604207896294a714d42078c3888bf294c233437988be0de2296c5090a59320626084b910b9307e0ce8c1e98fb135433f4c7b93e231e670b8aba972b06745ca4c73852a14ba5fdc53517f531c60cf8b8e98df14dc29a89aa938f271c12e4c6984be16ce71685b298c706cc23f484f8db6096a181c303109d31861e483cb073610fa62ec3d3128d316e1588b9287330e641b24c59876e13f262bce0b07ed270e29985351385314e1cc836298a30a4447b4c4f88421592626cc4d098612ec42e4c4d92c212f4426459b8236166a625c01d00620c4a61ac5351869311e29b853512fd31162848507114d310e4c683d1129130fe125850904d930f661e891285bf08e416f4c3d87a22432460c5050a12141c4604c398d42382c6d348d185f60d8a43bc8d107ed214e43b84bb097a214a43bc877098625d261bc19704b530d62998537136d30ce0cb8aba985b2f4c71c4a5389ae294a371c6e30a551f1e0cf819d0f8d269e20a8411134d30a603b812a983f067c3e24c1d882a24aa53ac50914e9207e0cb881e92d7105420b896a9837261442b86c3100d304e4c1840f12c9304625d84b912b9303e1c8836497cb067c5f24c0d882210544bc4c0b9c56149a602c5071dcd300e5a4899a94c70ae453149ef897227bc35d4bfd90a2399c5f64bfb9bbe1aea5fcc5f91b312fae1c88bea97e7199430e4bf180ba0c5a5f6c4c50a16155a296c24b0a592fae1d3836497cb065c4044be188a6141c6d64bd98bee199c084463d8496143c31e4bd7882a261a5e9c6911c5a096c26e8dac979f03f43d34bcd8a3e0a2a5d1c61f1bdd2e7e1da82a094df29bc6cd4b978a3a0cac1e24b9584962e3e5c785f704b52e3e22a866708cd2e1629a8ee696e3067c55dc24b04b525b655d854290df1a143398850860712e418140a78062007c053485188ae1314258484f909e130425f8850909f21bc261896c860712f425d884e814f0c0c17d80a696db)) (q (ReplayFast.packedGroup 6 0x2f1c61c4b95857603ac5d68cc1016e057c0ae8bc31772178c1198bc516562ed45d881d507822ef45e385788577009c01080d105762ec45ca8e149c2f07545da4e159c0e38545d9838305762ec40758bad19820e4c1ca8bbd178a2f0c23d815f1559381e2f18e07165537ee07680eb071e0e345e18dfb17790aee15d8e1689fb27ec4fe851d09f9385e01681c69983385c10c802d038e385c5e2822d1981385e5d882231766086470ac02d03ed358e0ea8d6286470c8c5d88b9598da2ed2191c03d05de0e3419a8473064618cc2c88ec300d22ed406b81d700f62ebc4f58e9504fa2ee40c38b95044a2eca706ca05176138262448bb0845308a40074dbb9b762eea703c0d71769377e06b8dda9b53035c6d44ddb8bc62caa660ccc11771374e24481c8801b00345d9832708e62812688c261038d154e17f8330801f0584032826700123b1c7518efb001e0702004c0090016154a263cbc5071a0e3c1c48bbd17862efc5e0832b1bee10b421c84931886131c688899c8f7f08440fd81d70f7d0a0e5d582831771271e10d81fb048519f608f8baa844b02541128ec68bd705845db827d1755178e77f813d176d0aee13e8bb6848b12bc10d8095139e07ec2f18ed30cfa17ac78a89c705760912660c277176d2ab604a8aac98db07440ea8baf1d662caa61cc47b071a3b0c77d832300260092468c37111a107be1ff8df682e7087403386a91ca205cc0bd81f903de2eca5e5cbab07822f0a5e3c33917812e5607c813501d62eb40ae83e517712df623d82ef071a0c9a5b3c43d01a1241e4838cc107ae0f443d3493187aa2612467c8bf12620acc47f488d96ce223416088ce96cf0ae415a8882918f2d9c4634b6399320ad415c887e9663114c2404adb876a0f2254eca9d03fe07ec5e54a9d978e07f46364a539b1a217a49accbf1269292e07e878e93e327c45754a1b950a032c50d4a478b523b4c3524a4581962baa521c05b020d282e0298106940f048408149f789fe282a4f8c0cb144527a60658a3093b727cc06589c8939b015c6ed49c7844e276a008c9d514960044190494188a20eaa48fc3350f4123c645688ef056624723b8c41712bd1cf625d8a5286c7105c20a873d074e1d32064ca4713e1026e29e80c9013e026c1b1474383fe07f461342cf859e13a2394c4150b911bee12689c68d571aac37d8b2d03f62cca37dc1fd03fe2d9237cc7290ee21d0c37c86fa90d711cc19346ab96622d8c1018b7c84af00c401782568c0714d425d84170cf1173e25c8b948b37105447243bb805e0eec0a486aa8b2f1054489457f8a82373a197c41111c50b1e208841511e10a3620a8411123d09be21c871a849f0ad461c892881f7093c07d825c84d3105433c423f856a1d8c494422b8b2e09a20dfc4bf08bd032e065823f09c613940bec3410795032e0be823f10d6032c27184e50792108413784ff1bbe05bc4a082910ff633340ce84150496096c521844682fb032c11f833309fe21ac27184e507920f2c1cd826f0a02152c24f84890afe05f454e83ab0dba0dec02e821715b629c20bec23f0666032c27f886b04de15fc115817d05220b9c66681bf03aa203c1e88806837f2b141338a4482fb08fc19980cb09fe21ac27184e5079609bc2bf822b0a02127c24484730242139c61e829b04c2166c1588a0702fa173c7418de30b0e180c52281bd81b6044a0bec1bd038206fc0be81d5058d06f60ba81d3037908ae27284e310d613fc1e58501093e122423980cb027a04844e689d713ee27a406d822b065e1b7414d805d04c2274c0898175051915fe27284e309fe0ccc1e58501093e122409e83c9067627344eb80e1065f04f427f829105ce333413389e484df03dc2a5813f13da374c53d821715b508fe0658121026a04cc4f08039065e032c70381350266278401c81210a02046c1378d81047e069c56d8a7a847f086416e854b03f20bac560823301ae2a4c03d81d5047d0cbe4f0850109fe0ccc19c833b093e2b94571857f065e1b746bf805d147d381e0b7886b819604842208e07026a04cc4f0803910d60cec1ec86430b1a01ec06b8ac09c0f138c272844f079138162848e2f157521ae57183450a02207e1d383108f8f1f1c40f886a89bb137412d4be5833a1a2256dcbe50a022b6c3e14be58a022f926d3cda700f5374e280804f035606140d3854b13da084a56dc19d10b1032e07e80cb09fe1eba065cadb0f1206740658dd30f5612543d083d106121e9c1d387a29ba7141c774824d0f29032e3c4819d1ba61eac28380cb09be3ba26e9c789092a1e841e887a70ade1ec46cb879495b7140437647b789c613941a083c4876713143db42598982374a00ac2f307660052065c4530a0e149c065869104b2198c2344a078456087456d4749843a06ea2bfc4731bb6122402b805d15de2a4c5038a7b0e92034c2bf4e0186f61a7a6fcc161062937d622982ca97f712e45fd48758a1221d221ec43d0ac1360653084e309ca36040684df3999623b26f8c4ff0a02378642f819f1325377e28089429bbb0f444c24ddb8a02184a6ecc2c111b1298627184e514c135960238d648a3f147c1474d97833a3252631c50f18c5356e6ad8d969ba7067c22f4dcf833a117a2c1c2c10a121d442c18e388ea306cc3a84dcd80c6035c10d855a985b14142608c2c9b97148408d83ca9b93) (ReplayFast.packedGroup 6 0x1f45da821d0bc62cac0ea8711155500160078bbf012e004c5de839300fa01c45da8011176208742f18b2b03aa377c01d8aad000a044a01dcbb500222ec410e8ddf001e2efc04b85e3165601f40098bbd07260754500847300ce2f02002c07d176a00445d8821d0bc62cac0ea8ddf00c6003435486a7000a09841338e9701d62eaa01acbb902c205945e54027802603b2007c013177a00ec0098bbd08e60cac0088013177a01c47548bb5178a009c11a8bb905fa027c1c9807d176208746ef800d13fa27ec6f4800f17560efc1e0818d0aca00cc01a80271772004c5de807d176a377c0088bb1043a003c5d583c1178615540b283bf05fa0e4c2f18b2b03aa018c4fe89fb090e030c3738e9681870034090811f04ea2eda013c013177a0e4c03885e316562ed40088bb103aa27645d98341129e11cc4688aab17763a0c01e8587004e358a03ec013177a131c5e28389177e00ee1a0894e804b09840068121021a19f2009c5e316562f1c5da8011176208742f18b2b03aa377c2bc8bc4802300941178bb3178a2ed46ef85e31656030c199803b175e004c5db8341068a2ef45e08bbb06460042009c219178a08bc5d98233177201f419980cf1bbe178c595800d01de004c2c38081176e0fac4f54013812a377c2f18b2b00c621c431086350cc213340b2815d0aa20b0c5e18bad089e10fc0f6817107c2004c0c08bbe81df2f141c680ed86822ef203ec5e31656377c199809500c600342578bbf11a22eec01e807d0b0e2edc1f58bab02c219841c68bbd074a2ca201dc03b03ae01f42c785ef138d030e012822f17662f145da89fd13f6030c5de84890ad6253c1808bbf095e03b430a8c5903122eda076cbb30bc62cac5d7821103ae03b2061c0c301de23445df40ef804a08bc5d98bc501860e341198bb9176a377c2f18b2b00c603bc1228bae81df060c4e840c38bc62cac5dd8337018600941178bb3176a03bc30a87bf175d03be2f18b2b17760cdc01e80c3004a2f141c6822f176602541198bb904322ed407781d7175e00445db40ef9bbe178c59585eb14a9030e0128bc5071a08bc5da8ddf0bc62cac23981c301de2efc4688bbb007a0bbc19b80c3059103be5e28bb30bc62cac25780c30ffa0cdc5dd89d1175e0844076c1fb0f99030e2f18b2b03ae2ebc5db89d117760c8c5e0402580de2ed46ef85e31656018c7548bbf012e030c5de8025070a0bd40eb8baf176e2f144ff8e950e8209f4110847317722eac0b0857c818701bc1c980d100561224076402580de00945e18395013a03440778bb2804b178c5958bc7070a025c5da8ddf0bc62cac5e28221004a3b1452a8473007627fc5d740258bc62cac00680c302ca058c5dc8bab004a047c2c38121010103be5e284af0dc103ae090811e81b3062c0e440c382c60594141402786762f02008c38d178208846ef8339004e2ecc04a8011176231b42bc401197820ce474a8615177209f45d589eb02c20042013c2211bbe009c5028c6d1761019e19c833b177a36f45dd4027867215e4706402590e208cc0138bb3095e00945de8723175e273c5da40278712281473a8473091203ac5de402584660bd473a8871071212bc5da89cf175e21ac4ff400d805e030c5de80f5175a00341c1838b070a2f0c5df83ff149d00360068bc3004a00840138264804b019c5d880c3177a00945d58cc101b2381c5e2847b001e2ee41188bb5176631b455585d30c6627e45be8bbf1b662eea06ccbc51c0e03d45d6800d17860ffc5df83e100ce2ec40618bbd004a2eac660847b001e0d6c5dc84af04622eca033c06701ea2eb407980f109f9019e06c8bb51bbe00945d58233177205841178bb3012a019a06cc0f5175a03cc017801b0042009c01689fd13f6071c0e484851711003601681bb176200341198d1103762ec40068233005a03bc23981c8801b2ee40618bbd01b200945d582bb022e16c43198ea503762ec40b180651982381c751822500190aee0dd8bb104c20094061842101ea2eb4079802d159a072a0ddcbb51bb6377c0128bab02c6030c5de8cc103aa05cc23d8bc482e718c46cc832681eb00940a080f50186362a077c0c3177a00945d580d90042009c068839507222f0c3298bbe81d70bd419340c38bc62cac077847301d609840128bab198200bc4fe89fb05762ec41338bb9176e030c05b816302b604345e18bad07360b9c07880f313962ecc5da817b03aa06ec74185871b760202061c2bb17622ed46608ddf018603bc23985e3165607545568bb3004a2eac0758267177209840b982dd139505ce6ef8173048e002c54d85ec8577122407740c39bb6009415d89eb01850aee07784891c2e2ec2061c0b9018603bc23980251756330406c8ef71bc635147044113977227645d940ef805e03b61c98341066103ae1c9801b068203ac0448b2a81d72ed46ef802f06820cc42398025198227ac0758de31b563822075c025175603644f5811280cf330406c802d1d4609840e54025978a2ed40128bb1176e03b4077802d04fa13f40e5402598da377c61c8bc3071e376c5ca806701d62eb40498cc11d8e3b0c72e81e305762ef423d8a3b00490aee5ca80eb175a024c66082bb019e03bc076802f13fa27ec5008dbb8666121a500ca0114aa11cc01e8dba987337ec6ef8ddb172a019c0758bad0126330476383c1177a))))) (q (q (q (ReplayFast.packedGroup 6 0xea44a7415582aa08fa0acc2b310e9044e0ac85210a060ab4089835d08ca05f4299854d082a1a84777840316c61614210887902821d5c46544038a662d8c394435d91ca056429082ad06ba044c232851d02fa262c4c388a30b06201a0bec98d190e247420a88f10b9105661ae82ad08ca044c1da854d02b2100c210817d134211941da816d131a23bc29c84150cf2186c32d8691123a23bc71a85511886046c1028c028af303f43d844fd8a720acc2e4417d82b205f42a683b50806044c1ae84210a66262c0088e1c82fb0ab408984fd0b2e295c2a683b502b2100c210811306ba0ab427e85970d3a15e41ea8c3d16c61e6408d817c8af30ab448984fd8a9a0ed40ac840308422b642cd811315e90566089814109fa10842bc815915ea0ab420a89130b362a0c50c8ce282b311940ac857d882a26320acc46511de14e40898a290322050441f81df0d46170c0ac80a1042115e61ae8465134213f4210814106ba0ab40898533002219e435086b31dde23b448d82b517fe1b3a27ec3fd15b5101e43d821086bb101c232835c880f144c1da866b085a101a1aec2ad02260d7427e88ef0b36044c29985430c3e0ab4465826b0aba21fa27ec53909fa14545af8a290a86187c24c85510fde067448a4551925223c417044fd8a722d7c27e85430c3e03f43d889290f3113f61268e130b2e105437d898c86bb0ab4089849306b90e8e126819d078d07b61da81ec86bb15341d1849d06ba0d7c28983b506620f141e5842107fa287c1a68551123a165c64586a11b3e13f40c5891717fa12644964551869a15442bc88eb17fa23a22bcc34d1abe0ad42bc8bfd0a16262420a85848af3229c2aec51502d9154664588ef131a093420a8e130b9203f43d8851511e113f63f987f917da1fd2089c11309db0ab407044e1930a12e44c444dd8f5212e43d6426381aa098a266c917098a246216dcaf919c5044e08983b50a9a21e41fe82da88cb15342304323871e0c8a19fc2870a51044e08982ad08ca133419f88cb11ba153423083a30932126c47788ed19962aba19fc4cd08ca0ab42a6846105ae044c19f84dd0582243c1d18499093613820f6c1ed0801138614d8c3d1add13762a6846112390cfe2668465055a153423082d705660cfc210842d1abe126c24c8c431a8d0cfe1da8879080205041fe8689079237541e6819105fa0e5c6f4833f08e1133643f854d08c222b41568889056a09341da854d047e0b840a0861b0c32100c3028d9f084222a415284a30ab9131e24d8ccc87470d7c2d6842d074607b2232c465090b229425c88a888cb1374263846509c212e4242854d10f2133447344e1876a153447584cd090a100a26ec2ad122a136625c8918899b05042a6835f076a0b04341860d0d721a042108401074a07b2263c54d08c2131c25c8994898f15344cf8461876a10e423084e088cb044c232826f12c911961568113121e044c44a8465090b108406441ed876a07b443c446789de0f2a089c4670932119c08984c7090a126c2168df2898f044c23384bb133a0ab42428421085a10e424d8c3d15b2310a242c3b50a9a21e420083fd079a0f2417e8397093637a2089c4670976121424682ad0a561a4434786990d3638b42fd865f0c3e23ac1378112890b12ec4ce41139b8a044c494881113361dcc07e88ad0f6222e4210842d1c6a2632089c7ef122e247407e85830f32222445c8421085a044c489447f911a233a233c4bf09762642232c3b50a9a21e420083fd16520f32230c519080f0ff41e443bb8292101a11ac50b04690d7e1af83ba840f12f41034443812a373221fc41502b110f61c28a7c835f39f40d7403781a600da1f7c1251af90276037809c87d7146421e43c789722e3a1dfc4bd18e10d6e29e83ee867b0ab410b432395860c52180c4ed0b310bb60b285550b450b2611981cc85870be419e42bb8a1e1d4208bc117042d0a2e3618bf31bdd0a26208814318ad0a1e783892885070b4c32a4275855a0baa133c19f021109960a189b884af074463e4245827a023211ac457098a11fa117c46103ed03d607a8a9d179107b61fe83c683c3095c17f40d985120a2c11980d8839f08cc0e741c99c3e09b20e3c5d503b5062e0ce818a838710e445c418b8d0a150c33385f9031506ee260819f0cc638b40c5c4dd08cd062630f892883031db42944171923614543cc4117834e3c640d541138826110a086c5071dd103d60508a9d18d6080c63f40ef814207f415f40ed81fa1eaa05cc62b0b120c8405c807a81d70d0409c40c3870e278a04fc06303aa087474b407d8c7e13642324067897e12ec4e0405980a602b201dc19d0076097a027c04f0115009e02c80270a0e269437f850900b222bc01382d30ed21b642818b6680b315bc013403b8d9a11a201ac059009e04fa013c5050a0e26cc4db848d0a0a26bc282881d0972135c0ce8b8e804b092c68c401383c236fa008c4151315003e27c84eb050d003639c8a4c800b004c5de839300e2178c5958bb500222ec40ea8ddf000a00d44ec8bb3007611cc6de8bbb007a003431c8eeb1df601e401286ea801b009c0098bbd072600ec239833105da003c5df8bc500e2001401a89d9176612bc03e800d03020d5c1f0836b0272113c5e1815f1c862eb201dc00f177e2f140098bbd072601c4002803513b22ecc25780111762) (q (ReplayFast.packedGroup 6 0x55c06481570ade0acc08a86911c31032638586051b46094428489df028603f412780c90646285a0abc56f1342057411f41518106022406682b304a215bc026811302a209742f88eef1b461bec13241558bf21a6c70c415194ea020a066c0890ade013404188ef11da0ae443a408381060224089887f0ade22b44508143047d01360418513019a013429888ac809b0334041808902260ab4026815b09d220441598493093205442fe8773136626f40a18be482a30acc08ac6051b46050c4c1404d819a013408a84330932127447f88db0fda067455d85f70bae19c40a884931209054628781b308a6120419c81da822b03345068513055a05445828341079215841db87ed0ad6123c48485cf11fd03365068513055a03342108151160a0d041e483b70229033604480c90106022406682b510fd033604180890226033443f824d114205540a186cf0c16183432586b9162e0fda066c08310fe1bec044408382260e9c06680830112057c15a8539092612340ab896312de17220b0c48d0585057e0668c83055a113c0b489e7019a1d9c1d3811318260e8404185390112046c0688d95038a147c24682b10b92019c4b240cd82be046c066415f82be113c1e6415f8a42113c1e483a9076e15aa0aec1431301055e1708f071c71020e15680830a2a05a20a8cb050799020e38b8082813b13e4574408389da044c041852101120ab42a5854713ce2c146ca8dd5079a0e4c068856f18b20cbc61a809d051e0ac41d483310b920b8430e8693074e12344b78e3911dd02760e283a90ad5020e15681690a420ab408d807f02a213ec6ca83cb086610c404e80d1010604fa03fc017004201ac03f415191ee329c119856f05b104de62e86f481130ab42a58547011205442898a0d160a04da0a8c2ad0ade247448d83a7121e246425d89be826f0f346ca834105fe0456249856a8113044c1568421011224444658799028603f40ab408988660ab448e82ad0226022448840c7838a328a044c411018e022428a8113086630d421082ad022a137c48d8143026e0fe40a88679107e1acc54684af1231054615680890a2a246c063842102820aac30686b9151a128448c41418952246209bc2ad0112145448d8433018e044c61a84210c9a192c30686b70d4620ec54684a31231045606380890a2a044c2198c3508420ab448d8505049a050c14483f70c92193433d860d1076129c48c40c7855a232a044c121022610cc210804d055a2474063811511961104444852305822444396872b0fde0f6c20881430c82022434483b1075e066c0c9856c822b0ab414d40c7886624740ad814d119624440a18c99197902264ba8da28107020c00f83290111020e08d82ad018e00d4041804b18ba07142038136818f031c65f8584813b0ab409d809d05b221ec1198ca704aa045204ec13b0236152c2a38cf1194632dc04e81159416133c10840d580ba11bc36e407f820e04fa026c113029a013406a8cbb198a01fc10f821d199209dc657407f822603340a6804d00fe044c066814d009a035408d8c6704c232ec09082ad01ae04546648277195e075443980e102c6335208ac113019a053402680d50236319c032852104c2048415682b102c204540708ea519aa0f346ca8393051e37dc04e8cd3196a0e1c11240d5819a044c0a6804d19760484156815b1992087c66280e1027604d409e8cd5079a1a2c6108c6716c237dc18a806501ae334c7528097070e3b1a03fc13d16c10136066804d00fe04d46ab407f809a033422781210882044c1e68df71ad2359c0ae8c88809b033422789e7028204842208113055a05440f583cd01aa0e4c6fb8d8f193627640af85df1aa216bc2d881e30cae1694130856f05b208cc69b804d00fe364421b84c5085107ae08d815b8ade0b5a06ac9e702420f341c989d90416035464e815f070e174432884430ba5035609089e7079a0e4c4ec820b043607e40ad85df0b5216c46f18ed30cae174406a81eb08862e9c09e8d7883d70d440a181ea81ab03541c48d9281ab177c2d48a891bc6056c10d8a79088603545d38c150c2238041b58d8905e20d52105cd53190a05760af85e282a3033422781210882044c15681f90b320d84105820d084e05740a885a30bd617746a985e3190917ae6868c750bc70fc41c38ac30bbd177609081770d4a17747758ea51b52177c2e9cb53027a32322d1cd511a16326c0bb8a470bbd054609a81331aee087c0ae8b9b00c6035c6bc809307e20e1c0a844279b0a360c6a4815f07e20e1c213864f0ca23a9422185df1742375c6484599819a113c0908441022616646c2815f0b4632441e685df1bee16c46c186570ba30fc41c384268b4704d46b74599819a113c0a081210b3203542d18cf70ba6178c2e88c8c8bc7087c53c83871af1174e2d181410ba617462e88a088ba7113c08983cd1bee35da2d1c0cd089e04842208113027604d409e83cd01aa087c0ae8df70b46174c0a98c5e8ba7024c1f8838702a229e40318b528b47326c03f8a788b33087c0908c15180e04d409e8bd1166e035c53c838f182d16266fe8a428b0b148474389348813034c204455181fa1e92232c0fd0f31055e20881570b8216f47018e0b10ed100e2108566819b15342a5854701990d766b08dc482fb03f43d74113822619ac1fe842d0b5a0ed41e483cd0a3a) (ReplayFast.packedGroup 6 0xd3c437435d897e12e44b943518832153a19fc41712b90cbe6638814822f0ab408b432982861cf2191c39f01a10a0627d8281079d066e107819b04250bfe2168b9e85b7104c4ae42d98a6614d44e042d7882e24e2163c5fb187d056e1608d010846050c0ad86b2858700bc0a442ab83be16ea153c411127d0a260cc8be084cb092c086424f882a3b9a10fc411082e24ea105c3eb0415001e00383788417001c10541a5800e3452068c00701a100ce0038032820b106423040ff83220cf203fc19d08a6092c31e8af080e323544a1824d0ff606741e3894480df07dc118856280db10bc2b0406b887229aa012c5390a6a235a006c4390791001e00680070e9d003600686d2804313ec23340178a120092006c735002e003438e875d00d611e403782910e0238643a2802108161c4c348864715661ce4038806d07960eb46a1406f8d7e005c09086d90e261d741ea8a410be501ae00b8775043d008e0e889d68043005c23c8a9102d62984558807e802f093c0108017051204145208022802f11e424d82ad002e10740568116804701bc035826500462cf40e88b3e8047074c0eb8c2e8043005c127802101fe008c0d2849b0de62904132428988f20ab45488017004618dc2a7427781fa389a132c06f00d6308c59d81d5184d09766178b3f03a6309a128ccdd1a36075c5bc424f82ce11e211fcb4d03a22d2a112c5011b81088e25d8ee6816f02dc03d421f8d7e01fe036807e84372e2c54f8b90841b075c5bd420b9a2a17a20f5cf11042107a62578d5483c70c1453941db83f62f7a0e4c091012e2f6a0e2c3b5141a144c2168b05079106e62678a4308e1066e02a81aa82f705ec11181e882bf366c6d08b0c826f04dc6ea41518e860012089c43d154e35c2066c19d17b229b2064c42107e9020e16986fe809b066c0418113009a2604476814302a2033411f88ab056219544d0404d809a0ab40af80c90f2a1f8428a887f0932239c2e788ea82af072417040c9855a044c026819b0372055c606815f028603240e28515093213720e2c14302a21264242415f824205b20abc1b902ae066c08988e312fa127449f880502821e9428a815f114106e6089804d02ae30340cd897911ca050c4c3835d01fa1e9c28a88a30ef6181c40385ff0ee5066e08982ad1222020c0cd82ad1235066e1568537009a044c14687ef0932245426c818a82bf0acc3bc877282bb1264376415b8c0a191c15384df0cfd055e15680830926055c4698113124e050c026892b134e057449b815b055a234c29c883f0d461a843258557081a12bc499415d855a020c249815711a6044c4938143049a14e402689a702b61a847778703054d056e49984b9091a24ba0abc0830226124c476815d047e033438189a082a30acc711877a828303f46e285b3022b0f4c614404180823abc76440a191c212ec47e40898aca197c2108e34810704540268113055a02841468089049a14e404185231226244444481430a42054461e8491122e141c29386910c0a191c6c3875705560ac40a0815707f1054604480a1009a044c156828d122624440a8815b09aa020c44485210e4e050c3ab82b102ae0fe43238e2882b713541568143049a14e41f689190e4e0aac25481b882a30ab405080831112148404481131222050c0268913022a0a34126853902b6196c0af86070c161834325854307f62464252867b091a05420afc1430eae0ac40ab844482b71814323875707ee0ac40abc4210846159448e41518a0e245a08ac2ad0142245426c8dcf0fdd0286044804d022630340508151022a03240a1897b1b9e201208ac083014212140508115101212e44064115822601340448c0d0142054408a897b097225fa08ac521022601340a180cd047e0ac408a819d0caa265208ace450bf21a6c08a84d50a4d045672285f11dde382c0a18ac7181a19fc1fd84210952159408a41518a72261440384e10315028624d80a0822b267c4bf814319c502860a8811502260134606808901060cfc05088a11306148429586fd0d320ac432f8c4e814304540448151028609342958af70d2206442df8605087e0aac0508d3e82a30224026811302a2050c4bc41518112044c0268c0d022a055c15882db049a14e40418979114626342908565084214ac51e86910c0a191c0a882aa82af1d5c5798606822b02240268113022a25e40a181570d121d5c3038693100e067429389850a0e12344c34157809a02240418523199a0ac415a8655188505461fc84a9131104560418523009a3334290811301120f4449f8143047e310c06682b10aca108408a843f0c8a170426a874a822b1084089893f02860134606824d0142111c32d8e2d0c0a39146a082aa819b1d8c17040c98a7228a42a1883f032217140ef8211014210fa044c2ad11960224041887f0226238c29b804d11ca0b1c51e80c91b3a1a6437e865f0562252c32a88ee8193235424d80c88113013466587e10112373c24d88e681130224064c8e7097223aa044c04d0936332a041c5090a4e020c15688cb0d36187c170826b056217a44774083809a044c1568159051a14e42848523010630f42938691123219e425c849b1229020e0268113055a056428485250d32197c34886050106050c4884083851a368c34182b1122624742018444809b044c2208089009a020c06682b302a2))) (q (q (ReplayFast.packedGroup 6 0x2941f68409098d029662680a504ef09dc40640a5893612345b681cb07ce313457a80a5188a148c2b7844309bd0296058881112ca2184052899a87cf00542e385bb03be0cf430882ad091a311429286910cea2db40e585010ba6175c29a84bb07ce178c405880708ae0d4425a834f1009178e0e5820c8bbb06cc4cd45d7841a1ffa2e9c20d1019171e2468c450b8e105c2928691189a1a4c2e945c78ffe171c42645d38c7e1ba42e8c53511d502960d98197014a2f722e3c5090e1230ca221c5270d2238b46198c370886136c77344099c5e30ca115c22b081112a625489488b8b12fc260882a8b8312fc26087c08b671f2426188028907120c37a45b186922ddc0e88b8c831b1b940c7406f8a76063403745af988a3b9a2d3c23107f60df410945a5882220122d1c41510d9073e0e785628b331b1c2b14485969e1214348458582a23092219c4331961160607a81230d5515ee481890a8a3b28d4452448b928637744c94321871a0c821afcb6311e10af615e86f70ddd0d4629e835081370d7c20d809b006507a60f480c0800f1474003848a8aaf0a9c2ab45759676074459e45659926217a2abcaf5095114c622e847088db2adc236452d96ee0cd45ba420d841a297c5328b6e841b34741068cde87c7016c18b4079843a01e21b9c37319d9056e0ad87da83d307a40ea83e283d334f40f48d588a3f147c5bd407981ae07541238f2b00f1147e69983371a6913be19d83390c52075c682446d9ae62e6c19b8d7483bb17540ee42a788da0f5c15344858c061212263c417109901b628d806c894b141c282899a87ab146c2b242c78f320f544894015802a0b1c4544017885a16b41da8016858f0b1c00a84a5074e10c2252c015058e15bc25284bb074e2252252caf511590b1e1638015087d112e20888ae85ef391444042db9b9e1f52163c01511460b1c00a8523098e14ac34c865f08950b1e00a8535114a12e4134c18b0fa9057e25c84bb113501f629386910d26198c03e400d876a146400641458a7228d200ac145123200540a2c5090a4e1a6c30f814505c209ac478414590ea0ac42f4412b8322381200ac015028a04ac24d83a70a4630f42cb8535150221020a2c015074e04ac284815f04d22474293868f1b3e244448981451b9109a624685e90562142448b87ef0a4e06cc163868e82bf04ac0268015083631cc28485270d1e367c48e8145193215620a2c91d091a1332095c015074e165c29a85091dce12e448a40fb88ae1314631401581f6005428485270d1e17ec3488e2d0256180c4b2815f0ffd03ee5a885350a123b9c25d890e802f2ca458040158a6a142400b81210a4e1a4434b868f1c5a19c45af8015146a12ec07d4015828a00544c241458a6a304451a801505b503ee7028e11008a123412585fb0a6a1cec3ff895f04d203ec0c984570c7a120417b814482bf0ae40af449190c230cc40843e397322e742578b7e84d3257c0d987fe809314d41344017802e22a400b80490f5904ae27482b110e9005e00b812b0f21005e095801707ae2224248889307c612e424d88a487c714d427784a50ade10b41da88ad172e0f8c45344ef95ea172451b88ac87c738e43478d9f0d2219d4262885117da1a541a683e30b5a2c82095c5090256012427785270d221e3c3028abd0f2913be024879884ef14245c2412b80921e6428485270d2218147028191009a356c3ca40158a12149c3488e2d1c223814022868f0bf6092c5e986750a6a12e422a883313de065451a868701f6104400a40498a12092c13b40178092005c3c987db0256223a00bc049002e1e7c3c685090a4a1a3c2fd86911c5a1e5c159815e895738b4171c19d1575012602484ab0f2104ae295869b0c3e1a642c086911c5a0b8c07e812b04bd12ae255852b0d36187c34c858100921f5417180fd0dc604ae0eb812a8957012407e85f310f9057e2848abb1816074461f4049809205b427785090a4a1a447168e11091a03b40af84ab0ade1ec2277c5090a4a1a4471684651c2112c60e683e9846617a2113c32d093d012628485250d2238b402486ed1c210126024822687cf105451e40498a12149434886630b6a1aec33a84b90d1e17ec3028e2d0a6a1f2c5b88048844f142429286911c5a198c1f382270b690f9e255879c844f067470880fd0f0d0126024883308aa14d4284824b1c2206542968bd305e6037c2bb85751e3e15ec1f383e909621b243bd82271e0106862e381a084d312f4134413788b204da140c4ef0501002605e80088393024c0e44257843a095a04fc0d7013d002605d800889f707542d344ed8a7228a226fc85f108a0f4442b44dd988e28f226cc3090f4512a61eb87b0894f10544c444a5882222820afc4c502bd103620b840c8923228c1ea8790890b10444ac4479882e226a1edc53307b50ebe15683af0b75119e49887a88887105420b8898887f10544514439882e105440042ed871e0bb221bcc8110b212f44c84431882e2252217c415130910a620a8806884f109c42184bb108d109e25e84c3127910362088966880f17c42fd8dfe880729bc3ef415b904e20843f4815b10310fee1d7820e87f30f5c3d4428f99d60a3a1fbca05041d0bfe2d68b2905fd0fb620b87fe87b714d441343cf8822105c4b4427b874209ea1d7cb5d042504de22d8136873f0e7406843798976) (ReplayFast.packedGroup 6 0x17dc2fc86670d361b0c5a4842f03e3126400841af835e165c15681f10e1a15f20f8c59b059e07c4217848f0022098e64a8197085107c62cd824d059e0efc25341af83e206b602682ce834703f43d0417b81fa1e22091c1230455051e0d780848087151429e836b03f205ec78881ad034611bc104871907023d041a68df71d6618b4760859d0222162c0a385db071a010c1a98262835b151c278847106f6085a0bdc547041e151c109846f0a7a14ec1b581f90d8a3acc6db80850b3a044419285cd0bb20c1417880c3035a0c7c31d84af02f50d961b2854e87cf0f141e683b901f10f5624c807082a316040a88584871733fc6ac820318110de62a18bf91dcd09b6286826d0d6a1a02160c4bd09650aee16082ba840f08e40cb82070bc2331a1b3cb6506c733d419c8cf8869f2504558846c86932cb459981d1165d095e4a98957098a25520bac17504ae07443a4433f9aba34bc0ea8ba0865311ec27d4265881e0992093c12914ba049c60c4309970e353c19b8d4c860713bc18183351715061e0c38210860716c467a42c985922e4a17fcd23071634a2176c45d034611c216dc53d08362c4216bc5330a6e26ba15ec415104505460028151040630ea147c72106cd00ae184890e80330064015831719f505160a28b1284ef00c4573409d834e0272070c0e1002905ee78f817a81c30a3c25c853501c209dc284824f0b9e201a13bc2d7051d038615e8277051e0b5c2e780e110210b5e25c82da857b0a3c25c8535057a09644168509049e215a15ec56f01c20964430428f91522cd470240e19c721a4433182d70b6a064425c82bd01c219d42dd833d074e077c364834d074a0df471c868f1b3e1a4429982ed051e0ab4282853d0a9e139420084211c360b042cd88e519962312176c43f15e90b5e15e8e390d22181471688a91c0a0b8c0c885bb03be36fc3f442bd857a38e43488533185a320433c82cf882a215a15ec3a701c10abe20a844a851f303433c42818a6614dc40e40e181c201f40c8845f0972381444e40e180fa06440df40c985620f5203ec06d001e01f44ae406d80da027400a807d001e0cfc2918281051e264457a86ed0a6a265451e8ee709161354283898f03860cac4bd80c9161d01b604e801500fa003c19f828105fe31bc07082af00da2642140c07d001e0a02157caf51329094602682ae80fb01f41288dcf0ffd094625c896080fb105c25f8dcf057a01f411282510fc23b9c60284d5101a202c5708329100901b626a851b088201b4013870507e90af620b84bf1b9e12fc57a881080fb01f426984d105950a9e26c87a0851f112426884db1c4d09de36083a1034a13a2112c4630449099629a8378845b08b41764145866e2c1a04ec265013a0296360820a813b0994386828f04ee003c052809d08720512052c0a51b9d051612c87bd028a1eea0aac24b049a1f4a052c0a502aa171213bc2650e1a003c147896b04ee02743f281450fb109de007896b04ee142444d88311b5e220c26184ec84ef003c181896b1dce110c13b428f8ade099213bc539107109961478277102209944b2428f84ee003c4ca427784ee0a9c1478af51b9e10e2147c2a7097e0a3a153c277001e25ac57a82819822264213bc27705020a3e46e8d970ffd0a0613b84bf1b9e0fb457a427782ce003c3768e8b11cd099625f8dce844b0c24038418f833a0992052c2e30b8902762e085b280bf1224140400f891a063c5b6809d0a46017c14f80a5009a085c007869f08e1003e02683f7001e1c64107418f831e027429182250936241a112cb5f189a0a3a0c7c50100be0a9c04e80a509360af46268c93191e09dc29a822501c213a426b85070562063c47442bd989a14ac24284dc854f0abc1a8428f947a094629c85d0813b126c04e4225986a1294070c527090a3b9a04ec05f014a02742388dbd01c22c3a111c3490b622daa08ece59051d017e24d80a50e1a0944156820f00be0294291811d120e1404156835119ae2db438c80850449047615682170c22059c111811c84ef0bfc15342518a46029402f8251120e046c09b84711b72088a128c0a500be31340b382ff09522bd42ab82d6823b027423840d9989614c202fc48d00be029408e80d902d50476148816a81b32db464b84f904aa11c40dc811b1b7204fa02fc2510a0211c4278805f08a237aa04ec11b026d017e28080a504a211c427c84eb09e213dc04e80d9023a094423884f109d6140427b80a509f2027406c811b00bd027613b8251014a11c4148810300be053404e405f84ee094405282cf020611c422d845d0162023402f803306c60af452b86f884ef0bfc05242518d3e0cf405282cf0b12312c16e80b103ea059c67e8be7149631245a28c2b1882035c0eb84f51d161f42111c9070b120a446d840a5891a31140528431112a22a429a8222814b12345b681cb002a1404052833d0c22094420583ed0ee237ac0d9831e84a3102413b8409002a029419e849b0c220ab41f3848d16da072c2808523147e0a741a78af504a225921a7cded02ce04d4006841e84a31234280899b133e310c0d983511306303c1a782508813123462285270d2210243ff8603101910262468c450a4e1a5c3388015014a0cf424d861107ce2db40e58523147e0a7420484bb1272257c1e880fb12b615bc4b2440982ce340a052c48d188a)) (q (ReplayFast.packedGroup 6 0x36e40228343003e00dc618804718ee04cc6e8873f0b5a2fa472c81f0808f3484022834302fe336402580371862036c032801f1a4a0bc4023809706da018418780690aee17bc0ce814e80d3007c69282f106da00dc618804700c206541874061806e30c406d8065003e34941788047012e189c31185ef0ad2064c0a74045808a348c00f8d2504c60184220844f1a4e34a4034806d02662dcc19c8d711b4a18ba036c01f1a4a00dc6188cdb0b5a32ac1f8855080d30184227804500d205a401b8c31193e1af4166827a80d3046c0224061808a007c6928d2305ea00dc61882631ba22dcc01c8d27060a0ce45f48d710172380431786251a42190c6b2836b07ba01465ae806c808b348c00f8d2505ea0e1463b805100f60c9c03785a915120d5c22b843d1ae20ccc03080371862036c0348097152a34ac23b84a102fe3364022856d02f202bc0598caa815f007c6928a89087a0f840a6406f803e34946918c7700a201ec6b8833305ea0e1403080371862036c034809704c606f40d485df1bf209846948cab1a3e05fc66c804500de0d5c31c857102ee344c4d886b108760532037c01f152601ba03dc0371862036c00f8d2505ea0e141318a930c5618bc5448de306ae06f40d485df1bf209846948cab1a3e01be060814b0d62157c037406198ee348c00f8d25006e30c41318b73007201ec0308d7080f72dcc69183391a4d014601b8c3118ee007c6928d23070a098c1b580511a420db45f4861116e606c402380c500c318bc3198de30b2202dc18a405186d6348c7008be900a22dcc1a383cd00b3113c6614051803e349413183051a4d012e4f68be8803f01445f4801f00960dd4056401f803e34a41a68b7300c2035c68b401f80a22fa41ba8059003e314a02cc051015a2fa2028c34d00a2034c694805901ba32aa02cc03702a630c2028c037186201441a1807b015e07c472182fd072e37a407981ef0791014602880591a4101466918d270696014463b80371862098c54a82ef066a039c074876b071a34aa028cd2704c604cc0458051123e3482074c03f0c5618bc3128643061a0f64209836f1c39039e1f78de51af503761ff814c815f04cc046407b80f60dc417e83971bd2253c1da80af01ba2b6a069cb7301a6018206ecd271a420e9c249848d120e122c46480e1128e0cec0998b72815f00dc61883ff03e101ee17e83971b860eac216841903d901866928d27006e30c45b9803904c60e4403080af07560ccc03d85871cea0d146938d211af603ac69140af806e30c401c826306ea0dc45f48d21067601ec2c381531d2232ac1f781c280c32dcc02d84411a4e00dc618803904c6348419d8da680b72dcc02d8cd904c60e9c68b8a3f1a56035c1108da90b1e17bc764824317d207e4057405b868a11bc40f405985f601441a38060806f037401b8c7701c6016c6908d27025e2dcc19d805881bb00dc63b805b1a42349c06e844104c61634321812f16e60cec1ef803718ee037407184cf01cb0e9c03e4037806e348c5498a9701ca00bc07380e907260d0424340e580b6348469380e506660cec1fa40e58b5632ac13185df1bc61634089805984c60d6201bc037074e037201bc05917d20c6c06e803718ee039422782fe806f349c02d8d21066a0374131812f16e600dc2c38e751af6113c69440e59a4e016c690833501ba110413180c50c5e378c32185df07be32ac03e80e5099d016e0808d231a4e36e45b983391b722dcc7008be900b6098c01b85871d22041c07180e5064a31da089c36916e5040606e83a71b7a016c0b040dd820203741ba805881bb044c5b9834b01b9044e0898be8829f345c69582211d91044e1c18d2101ba0d0469182ef0666098c01b85871cea0c846954101822604bc5b98d2501ba0ccc13183411a460c4c02981010227349406e833304c631dc1a0834b1a462dcc1678d7117d218bc02c8de306d6177c0a7811287070d1406e4313859e2fa20a7ccab07c2053a0dcc24b080e384206ec3131a42349c6f38b73067601c41898d211a4e379c5b9833b007a283448382631a2e04b406b8c77026e01ec0dc858701ba32aa189c31314850d6601b8a0b17d10c4e1898d2304c6038c0728dfd18ee32ac2ef8de31a4e0fd42c68263067200dc1bd8be88627016c5498a970c260be4189836b07ee32ac521802d01ce038c63b835908b22bb21acc2f904c6253c1988c5d1a4a033c1c18d290bbe0fc42d48a8906b207dc06043f780b6299a0dcc0e503710fd66f38b72870333641318b731a2e28fc1a9c20304550c962ef8caa860b0ce4167c2f5070a29a401b426384c62dcc6938129140e30c2131c34b024202320f8c1531955070e1fe8c76835f2fcc36141ad9cf60baa068c1c315c2241a009c28301a100462058c0d0a7a06bc009842f01c2004456e81ad085206bc009842f01c2004421f82e30bee199c361849317ad004e182840b04c600442cd8c0d0a7a2c4416781f10afa06bc21f84a70026181c7018c330851098e182840b181a14f450a82ad059e166c0f882630af90c160d78499002a00420f8c40b08c230320d7cc0d060a10bc29e840b035e2b740f88010860b303429e840b035e28520f8c57f085106be0d68305035e2f5c21481f1051610ba0f8c1af17ae10a41828ba30d362d240f84305835e165c156859b085209341678bd7186e) (ReplayFast.packedGroup 6 0x332c0348050808b026402887550dae1cdc283820707a21e1437881910089022e24c876080c301342f3405d944628942a7404f97de2ce40ea8c008037006c24c8a0d052e013c149810302f60174249880b0faa202470885f70be2199c03087c30982099a030ca0d05261f54404880b08a61b543688513052e1e2416e81f9009a0b6c40285370c7a042c17983b1036a06dc24e87fb011a0c2c18e857700c217bc0608241189101765068297009e040c3c4817b00ba28bc62a880908d61f0c0268061018202e202eca0d052e013c149810302f60c1c087831d0926202c3ea88091c22114c23585f70f86199c588846906fe03fa027c499093a283414b8293020605ec1f687d50ffe20241888a03097e28b4550401b8926006a023c31700ae085a00dc49d141a0a5c1498113016e006c027804700ba03b40d180ad036604ac08c405d88de017408b81a6808f283400d8297009e02dc14980ed015a06cc18f805516ba02ac1be8b10803703d405b8a0d052e011c045829301da006c056c0fd0f21006e50682970d960a4c0d9831f009a03e46b6801b00c202b207ac08b009a283414b80470d9602dc07b8293020e03b43c881b3063e03d433684ab0dda04dc50a847106fe1a7a07aca0d052e03dc0768293008e1b2c05b81070f22143c0d98a0d052e011c36580b7063e03b45068297093204cc08086ec8117283414b80470d9602dc07b8293149603d4083808a81eb02ac00d80f8808f0cf405b80f7141a0a5c149804701ea023408340f59496022e08f85f718661e42023c047141a0a4c07c802d03e9011e05b8a0d052e0a4c07a8047025e292a023ccdb0f2a03e400d808b041a04a40238153069103d6506829714962f9c07a81250f2a04be66385f7023f199c07686c302b902de07b8a0d052e0a4c16485e50396185400e802d011604fc08f80b70af203b452581511de21e5422b84c50581044e5068297052613fc08981cb039a00b401880cf023e0cc40f1812e827f02ac026820e8227044c09f412f825e0f3209fca0d052e040c046831d0267144c5068297052613fc1f3812f85d21132089ca0d052e040c0468113025715ac24c8276820f041c106410b8496143c2fd86170c7a09c424083ad02163902093cd3b1ad607440ea8d0f095a2ea208cc51f0a5a0cec19c8d30820f044c0938107024a08fa089c25d0aea075c0ea8c22808f011c5ac81d116ad041e0938a5882030c6c59840fb87d6154a079c1d116d103a61258c7b057229240e8826c81cf18a410d40dd84f20f92009c3eb0025036e22982e3033a1b6a069c1af05bd03163c4819d0f2a09341e387ac818713b42a181910c1a0fcc10740c187a6014205cc49d0ff502de30a818681670ccc2b240b1833a08e40dd81dc815f26b40ce881a814f229c4058c3310b5021e1d38451015e02cc057849b010e05fc5ae80b100de19bc5a1850119c22854174846f091a029c1d083310b5a059c1a78427043e2bd442584a917e902c629e8c0f028d029e05785010936021c35681490932214c3378b5d02fe11bc24681910742029c2b5866b028e0d3c10f84ed11b102be28080b7010e126c0bf80af014e051c21540a78742029a057c0b7016202ba05bcb5d010d02c65f58b43058619aa057c501010e126c0bf8147009a3702043c499089e1c6c1d380af0b5a021a057ccd11685021e0a68087074e003c246866b07420ea41d389a1133a059c22789991386246c2628963015e32c42dc889e815f131428584bb04ca391c15a88f8810f02bc0588087074e003a058c2e705d214041a883a7074211441b24087893602bc046848d1332140405983a70742113c228808700de0b9405880a7016e168451f8a05017215ec12b85b7084a01dc1d940b99ab233fc0eb8b9c816f209441487cf098a0e2a059c53b0a0213a422882e4815f3bfc280829f010e09446e040898a42101203dcde114f501be2808dea80d31bf429582b101121a62032cb93073a0692030c41d15b90146030805113090186403819d00222c744c440518932014202dc1430d050146028898b00b6228c28485270d2e19c4008898d15ea2624030898701f6201a028c98b00b6228c284805110ae01944c2850111ca01a4702852703221a443028159122637b420d897902860aac41d406980ca261402d88a3131604ac00740659316038402dc8e500b6244c4c4898b002201944c68af515fa128c034406593121d3403284bb12b601b6141839e80cb262429a898b00223b9c2838987091a0192034c2b50d2901964c28dcf100d016e472898b0e1a263402d8e3880c31234270405b8d221814716805110ae09347228dc5032216ec0ef82a5056209d41488bce80a323940fc8051100e093461b85f70cce124c24c8c1b130d01464c58259130a12344c385070a4e1a447168cc7100d012e19d8dbd19e5011e5aa8ca103aa3292022c04d042d00de40885dd1159007e00f83410089007e0238b730096348400f833b1a4d007e0258d21008e011400f8d25006e098c3d0813f0786016c1b68be906d614bc028894680b7098c01b804b186234843d08047027e046400f8d2500b634a41c382f116e600e418686230c420d5406183e11c8632aa02dc04b1a42011c5b98045006e098c1e0813f1a4e0cec3d0404b808e0114025805b0271012e0228e0117d20dac06a8381008f)))) (q (q (ReplayFast.packedGroup 6 0x33a40b540758e3239dc06c40738a7a303c0428b5d1cf90156156850100fa0cf4022c043154500ee72287e6805714dc24b400f8fde00ec48a8499001e005448d400f801e00ac3f7803b008a2452007c055123624740078191192a232a007c02b00a2247403984231222108402a891b01da01d400a89150a42003c24d841b13ea0ff416a407581da247448c8055123614cc0158011122e2d24593869080e7015448d891d01da133455440558fde126448a803b833a03b448b803b1112038448d8055157617c42fd87ef0a1e0d7c707405581da245c06887ee807700ec01580bf02e100ee00b86911c5a3914465402b8fde021c48a819d0056246c01d8889002e1a443318087122a16d448c403b8056246c043891501da063c48b402b819e021c48a87ef01da03bc0158515122e22240d9819d0a1e07e4229872b01a20154255891d00ea17542fe866d03b2383c6318221058a1324039402b893a02343cc87ef121a01dc043891501da245c229819d01e200ac07a833508ca00ea07ac08716d61a342328b408057021c2b5827705f200aa078c08716de1a342328b4480570e9c01540ef810e2454420819f01de246c07689170fde1b0c33485f91866097c444851508c900ae0158b6881df245442084c101da245c14487ee81db123448a80ef1196124c48d80170d2238b40768e4481df123448a80e10926246a076c19d0fdd034628784ab0bfa316c70740cf893a243205fc8cb049a0484067891b058e02fc24a89170a0e119439940bf8fde02fc02840cf8fde232c028849d017f0504486406f883a010c03740bb802e1a4433c8af511f502e61e88050802f02e41d380cf01a202ec71c80bf0172005c6098965133e08945fd40d1817602e40438e391329033e24a80bf817602f629385071c72266a05dc0b9010e14ac29385070a0613442698435020a320c1d4843300e20e9c1fc83d7079e0a9c1ae82ca817302e429585270a0e38e42918c43092a266a05cc0510022011429585270a0e0f440388495131e202c58f8996816f0de426884db1dd10006000822c813f000404f40038002000a058c00113a902ae000855a80e70004749404b809636b2032c07308a6006c0328c1f016e1304055884f0496222c14587d6815702e46e3829500d60ccc2498065183e01cc05b84c1021219a42fc825b049202ac7228463034e006c2b788cd017608e41b180b081771e2c1e988128173019460f8073016e130408486690bf2097c7228463034e006c67c8dc7052a233411c80fd0f1502de03288548157144429d84ff01f501ce249801b00ca01ac231892310ca067c0d38817016208e40398cf900960d9a032c0ab016a1b0403240b5815602b61d3816e815715bc29d804d083e2b7204bc01b053102563338b46812317c429f810a80d701ac0488071093a26d44d6881b0752269c58f409189360f544a6408f849a0632035c08f00e20244479849511ea141c0358082812706743f84091849a25ec4028495033a04344be408f893624fa045cabb05ed020e29386911c5a3914471406b833a1f8a02ac1b3095606740e3402f857e03bc0ff8cee801b106c2a7400b957622aa004cdc7001a09e403540018002022c3ac88330cee1a4c71c80090ade1d92004c097012a004448040018116002400087831c721a442df877f010e1ed43bb40098002022c00486770d2638e429387810a0e03da004c08b000200243a9848d0f023c0c0558093012a1814154871e8013022c04b80950a0e12dc29387810d22021c2df87b50ef90006000808b01560b7400a8007810e0112000c0010d22181405b4001811602ac16e80150a4e14ac28387530ade000429180d0800300040178093012e024404a8bd506c232ca000c08b01560b7400a851b1e22000415182d3023900067888007011602ac16e80150a4e141c3a98261001207cc11780011bee2bfa000c1f90016000405e8093012e32a465681c11972172c0e881a08013022c05582dd002a149c283875304c202d405f80bb017a024c04b80cf05a6159c0418ca9197232b400481d118ca05cc1e08cce800f022c05582dd002a149c28387530a36001c02a81851e22338473b87190412033c08e81c9010737dc5848afe80ab14ec0498097012202541f5802f14b62f5465982b70cde293a017c08b01560b7400a85270a0e1d4c1f5851b0a76025c04a8e591c8603c46c5802f077237dc1958ab5090d001e04580ab05ba005429385070ea6020c73b814d0a92022c05582dd002a149c28387530a3614ec0478093012e024404a8bd5196601541bb8007051d02ae04580ad017202ac07f80ec8157022c07a80ad0e5a03840558e390e1a1e0a07ac0b9011603d407c80ff811602b471c80b90e5a1c343c040f9833a022c0568e390e5a1c3437340b9815a02e404540f7891a1d4a07ac0e1015a03b638385090a4e022a05cc48d16921d4a05bc7b90e3d02b63488605015902ae2da83191065022e04580ab08221d1a055c76f0b7a3bbc056408b8e2a219c045810500a1022e3b2808b0126025405587250e620aa4303860b1c06170c3da8777010e1dfc53686de815702ac056c7b90e2902ae3af8097012a182433984b709261d4a045c01b0ebd017e4838aea800f0e64129825500660cb402f800680d3325446f404580261c343ad872f0a36022c246849b008a) (q (ReplayFast.packedGroup 6 0xa6014801b130100a603a89830a0a14cc0018087093600940208e051c7221540cb80290d21010615788af105e22d41e88ace807b0f4424d8024807312643d9402d83323392014c7c51032021c02488128047019c4b885b512ed00161308014800300041a580050002379c4f84005848a0006011803d09c613fc27283cb000209e4173829a8003278456084e3007a139400283cb00460004199802915de00b400f40238082000427384ff00720224011403980822b140008a99043a279406b80f7000a0ccc28082dd048e17b47758d630b3e020401c8a7f02421a3451340418bd200141d4803d09ca01046e5816a8083152c01e84e309fe139402282eb053a00c609a83ca805b0e341944029807a2c4c4f4860f15c900060008041000a138c24a81cf00520fa41914001808200141d283a9000215242728db5092a072c016803116860eea022c50109fe037a020c54b000a125450280ed041e0ea401e84e309ca0f2c6e5827d15d6036403d403d86820012011c29b15bd0016002844f00010016271802309ca00040128041067201141e580eb0046009402084e309ca000419c804507960e54065833b007a28ac510837b0b2603546bf8473000a286a01ec023004a01040008339008a0cec27184ff09ca0f2c06585010916241c23584df007a03a409d8ae2808b032c27f8907078228c40988ae4808300042278023019627244f084ff0276241a01ec54b00a62b52011c9f30002140401e839b00822b4c5838311139a0be42c983c106d628441f18bf114a228e401180f915090106569803d0a0201041b583a7008a253c1ba84730912284455281d502ea2a140d381f90eea08aa022c001007a01041e08a51164a08841b580d70a0213fc58d82f1093e0e24000839b08e612242658aa5095e08a455c89b115f5010602c8000807b00942808041062200f2020c025007a14043578549003200042a484e5074e0dc402083bb1b690106000839509c6011403689f68003138c2728001078900f60a2833b06722c0a000c0f100be1edc012805d016614040008441074e0c4401e833b09c613941e480cb01c628aa01ec0d700c6138c2728b2504420e3c1e4813501ba2bec0b285550ae602aa000c0f101661edc020805d00be0e4c000850109fe089a000c02509c613fc2728331079211cc24480010676241c06581311455000606b806309fe2c1c5528b25007a000457d8279053a0a6c09082dd00f1010607887b70a9214042a5831106f636f417c836b00320f8c5f880470046286c0778a11008208646c040f18f6e009405985010a962b4c19c80f115960c4417c80d514ee0e9c02380ee80471224011405f96462b5c3db80250166140419d833916162c54188837b072603546bf836b074e284c543802300bd038e098810280bb02cc02e80f480bf03041a9405d80be01741d4816a80bf140427f802500ba017c1d3831101c62baa02ec5490a9604b4522805c81f3080c09140e386762b8a059c4e309ca0f2407c89f313ba152c27f80cb1392038c23a8885138a085c4e9820314a602cc1d4802481f3278409889da81ef2a640ea8ac481eb138c27283c8804703d401189d303aa29c2011c1d7004503d64ee8a7703a62a3a076c5010a96060c07640f193ba0cec5644005943a05d400240ef804a02e46f840ed8336069a074c5010db901ee28084ff034e01ea06fc8c701c211fa06cc50108ce09646c640cf856a172203fc24b057206742fa403b8366298c63c807f01d20a140dc8237047a132406f803a8187142c0d9824b017f0ae40ab407185721722012c3d500e2021c00880c3017e009406780170d2219e44a284bd1089033e06188930a12149c3488e2d108a30cc3fd40c380e2021c4a88415017e21243fd819711b213b425e8954817f002c03840ad8ade027c4c980c3017e229400888090a32124c4c781b3015a25744c884bb0a6a115c08586a08187027c00d8992817f027c4c9851511ce01443d48809013e264c0a0849d00e1027e03a809f002e1a6c30f800f05c20ac432a40b18a46096c70285f9199a2afa052c53f016d028e07080110a39027e03a801480ff01fc29f80da805f0afc01781db17ed02363e184bd101901de568844480eb1c34039c0a30415011e5f88046809f0fac022c1a50ac5010e7228a6f110500fe15a804d018500ee0b180b08017021c0b7800389360ab4043808d05da000c0f281f707f5000e00182ad0a02010c0058aa3052206b2005c08702d5000e05f8003008601ca001c0bf1d6601141048191091a28140528499010e126c0288075055a14042a7840b01b209d414e8d6d1b6e04ec1b98121029a01dc345800b1886260c0678ba5024e0e2401d83f116c2319c6578003197500ee0278c5f174e35a469c803f013d002e005815b100a108c139865b0cb238b46cf8bed0075002e005842301da0cfc2aa812681db0f444c0400b888e196c32e8e2d0d26367400540d9808a08c473b80be819f20a41e88402817f02341768045010e126c1568501067a11c42788aa303ca07da046c46f1c020cf2042c9ed067901161d782ad0426140402240778ff6224c03b8c43157638142f8899911b217ec15d4077867e25245378dd880eb126c28082ad0a7a00341d78501055a14f42a780770b4e003403a4077810e0ab429e8501001a09d424d80590272) (ReplayFast.packedGroup 6 0xb4663800f050e2182016c835097a23aa011c09f002a005c3488023191619e2011c0110043021c006c09f0056003401089951c7200843488e2d005a2162006c09f001a00844ca400d809a003402180e50322027c1d38e390d22198c010840d004602da006c00d02d5008e0108023192a0282015c021101200cc3f080350302064401585290d361a440c4800f101a012402a87c2806b027c4084033807a00ae028808700422022014c49b0051008607080170d2200cc0c88e2d004206fc0154033804201f2015ce4511b9008601080e1002e1a4471686630b6a39144754021813e038400b8693033a0f6c40684b90c7e00761d38010801b0074227800d003a059c46484f304a200ea00ec033003a003408d816f004200d45e683011b2a0814210802b004900d600e809f001a046c13f8483091201046db83cc804300d408d8c510c0200846514035859a031a010cdd3004100ce006829102dd00760b7804b001a0a44019801d04a6329c502823b027e07aa019c00d0522012c08d8033006a013403e80a9042d00ce00682910066095464b4033801a017404f811b0a4200cc1db81ab00fa026c630405d80c2012e04f800d0096096443087c31b2e20d2025c0170d2238b442c8809005b331c473402b802202e403b8050801b038445280e100561254006402b9012027c4ca898f0b06239a004c0090ade0142004c01b001e126405684930ade01740608011034e002428a802b10b60344416402b898208e450785d5009600b2004c01b093202b4249851105321e3c3d580090d8613040028665005501760ce80ac80b7165405a4053838a0012023c04700a6016c0fd8d050672341a02dcd4b06720c22029c04706760cdc18481fb1a11011e029804703f62e1c19a8b8280a72da40fd8b80808f2dac19a8b6e808b04641068223060613bc19a80f2800300040f0404380020d42020c00106b500ee0008dc0807300042a74029801a1234012800d010e02e4028800b013e322c4608525010e00442d7808d0d2238b405380291152012441640298d2e19c43488e2d013e06cc2488c33046a2172006c015001a00a421b807501c20b641d380a280530274006c0e1004a00a4006807d032200e41e88e05117500e603e819100ea038401c8a6f117d00e603e819101c214a43488e2d00850036014802500a2000405c807501c226541568039001a001201cc5290d32197c4a5400d8a7a0032014c0e100ea265400082ad01c20d4400280291c721a44302805b11cd00a600082ad00520d44002841d1bd603844418143022232540c880848053038403a82d900fa064470288bd08f2057c1bc40278a6601c2002c045000a15bc4c14005808a021c0028027135a00e428a805d092626a428788150366092c05f8052804f014c0138039000a00a440d851500ca1f5c4c182810b4a01c2014c029000a2602014c053004e00e4022851500ca124c4c18533005222cc03883a7079d00a601c8515004e036c0668880804f00140148027124e017c01484b91249009e0028027008e0102013c499008a009c24989a9097e0e9c4b44027808a019c013881509722062013c0390a2a009c0318881007623ca033c98300ca0e9c4b384bb1355018e02280390a2a0e9c031805d097e225a031c50b056a0934031403b833a00ea031c1b302ad00e600280270f5e00e401380c4800b027c0028053002e260c14388e2800b0114043800480bf1264490405d893222c2013c02700d5011e0438044804f011c4c080450882009c1eb8d2d11c5011e07e80290932003c4bd806513061bec471404580c6260c02f805d008a154437d8794808b0144023805d00c6260c07e86fb008a019c01287e301fa0674634811480cf1274023404581fa1bec0224063808e017c24c806500d6268c3d988150282011202fc05d008e126402f85151162092c24c8815092626a428781b302ae0acc022405f808e145402f8e2d0c36011c032898300ba09ac4c1805d1252220202fc05f011606743eb405f85c6201202ec02900be01743cd405f8052011c24c892100ca260c299828d124a12e407e809312d9017601480470932248403289830a660a3449284b90a8617e428a87f105c6222a023c04700a700a4007404780a2238c12680471c8a17e434d8053002e001424d80b080a7011c4d3805309da010602089ac808f011c0578053934e12344cc8053130626d428c808f001621a2029c189056a142c35c85591c3613144dd4047808e123404f80bd050e260a023c005008e0f440354047802e1a6c30f86990cbe0a1c71a82e11306108406440058052001407088b08053017402880470036260401480751306021c02f80170d2238b4616832f11e5011e00d898100ea260c023806700fa06440df8068808f018c023801b130201d44c188f300a63a2a033c3a7008d018e00d8981008e01bc03e819100ea260c282808280bf218c41b8d970f89017622080478036260403a8029008e004405d40478a82006c4c08075130614cc4bf8a8b097a25ec0018854808b12644794041897226d2014c02900820384458805d134601d44c18e051c72011c0c886910b7618140ef804480bb010401480e1116229d4029c0fd02ce1eca023c86300ea260c28282d71c0a38e4127869104021814022cdbf11e50106014801b116e26b440d85cf1369))) (q (q (ReplayFast.packedGroup 5 0x600185130002124c4568811133600dc17184530122036a004c00b001214cc007880d0972033c3f040098016003c220807f002600240014013963e22a2006c4990005002e00d8002800b12fc1128df48007001400b8003007a002c0cb800c801700040028019010e000c032804b0016004a006c011001613b40164005801e0034002803d0016000401d85330cf2186c6f78016801b00b4000804b000a002c01f803a8017002c015800c8017002c01e84bd00290076125850d02ad00660b3801b00a9004e002896c800f02b44ca4005803a0172000c0010032001c0098005000e00642b7849d00ce005400680650caa1c3458e82b100c2017c0698062802715bc24f80098a2a0a4c0b640058002002c02682150025000600f8511012e007c24e8511003214ec5068561000200c400f8a0d027a007c24e85110032009403984990a761584000805b0b320edc0d38421059209bc00285370ade008418b805700121f0c0d3801117ce1aac19c802f0f8e10dc70e4021877a011407380470f8500060008c5c80130024106401f803212c4011800b0ade004400c80670046000c14d801f001a00a4010802b89720052014c1b300660e8c0214023802a15bc0088519004600ac04780288047146401e8023009200cc103804f0081008e00c80670a1e30cc2f885fb0dca383a010c0030056008427e8022805f339c5f181fd19e9006600c849500b2145a00cc0390dfe15bc1ce8493091a26c400680150a6a12e422a8019042600440328b188033123424a854d005e00641cf402f89260e7437f89b1002a12340068039092a0b44141829b00d205fc017821100520e8c01a406989260a0c37f82d1053608cc1ce89b1091a00e402681a7005e28fc01440398dfe14ec04c848d092600340f3806d073e0df41ba803905a208cc118829b002a07a40aa83bf009a00a2001c003001a005c0ce80690cd217e4722802c80d3000c0068017033a16d400a400d801a264a033c00d133101960068de080c7003415e4061801a168a02fc00d183901760068b5a80ab00340be404b801a270a024c00d0e1d010e00688c280830034448403d801a217a01dc00d134100d6006883c80670034443402d801a23b2015c00d0fd500a600687ce804700343fb4021801a1f7200bc00d101d00564ce800d802a00a40064015802a003400b86911c5a0084008802b005a331c0cb80a50006005c3488011004500b600680150006005c34880210022027c42e85350046093424680170d1e367c34b867110c2216c282845717da1314519847d08420eb418d82a0804700b433c4015813e0034011802b0016005400b86911c5a) (ReplayFast.packedGroup 2 0x17dc04a899a800b000c28a800b002e14dc0078013074e00140c584bf0df62372002c0030ffe127424980051015004e07e80c48003004c00040178006002c02940158ade12e44cf4013801201440058003001e004c25f83a7112a1ffc24980c312bd004e005800f0a66009c13440098006002c00484410aba)) (q (ReplayFast.packedGroup 1 0x124c4c781b300390026001800b000e003c28a86ed0df6239a002c00100061264404400180060024028856f000214540028015102215e40ce825f0926) (ReplayFast.packedGroup 0 0x80110822005a000c001000a0034004800b0006001c00788a50572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24824 : (runProg 6 (evenMask 217) (s24824,get4 s24824 0) p24824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h79 h80 h84 h90 h93 h104 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s24824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5141 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,Z6052,Z1083,Z1083⟩,⟨Z2342,(R Z6989 u88 88),Z2342,Z2342⟩,Z3579⟩,⟨⟨Z166,(R Z5423 u93 93),Z166,Z166⟩,⟨Z1381,Z6368,Z1381,Z1381⟩,⟨(R Z2637 u52 52),(R Z7228 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3825⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5577 u93 93) u117 117),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u65 Z1701 65),(R Z6600 u119 119),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7532,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u1 Z830 1),(R (R Z5766 u42 42) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1975 u118 118),Z6821,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3337,(R Z7778 u108 108),Z3337,Z3337⟩,Z4691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5174 u84 84) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R Z6126 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2401,(R Z7064 u108 108),Z2401,Z2401⟩,Z3620⟩,⟨⟨Z247,(R (R Z5465 u42 42) u106 106),Z247,Z247⟩,⟨Z1461,Z6426,Z1461,Z1461⟩,⟨Z2722,Z7307,Z2722,Z2722⟩,Z3873⟩,⟨⟨Z546,Z5626,Z546,Z546⟩,⟨(R Z1787 u43 43),(R Z6672 u119 119),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4400 u93 93)⟩,⟨⟨Z887,(R (R Z5788 u42 42) u106 106),Z887,Z887⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6852 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3386,(R (R Z4839 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5237 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1204 u56 56),Z6184,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2454,(R Z7114 u108 108),Z2454,Z2454⟩,Z3726⟩,⟨⟨(R u7 Z314 7),Z5502,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1566,(R (R Z6494 u28 28) u88 88),Z1566,Z1566⟩,⟨(R u62 Z2790 62),(R Z7355 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z599,(R (R Z5665 u42 42) u106 106),Z599,Z599⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6741,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u62 Z3191 62),(R (R Z7639 u88 88) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4540 u117 117)⟩,⟨⟨Z943,(R Z5859 u117 117),Z943,Z943⟩,⟨(R u107 Z2233 107),(R Z6897 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5276 u42 42) u106 106),Z88,Z88⟩,⟨Z1341,(R Z6256 u28 28),Z1341,Z1341⟩,⟨(R u121 Z2548 121),(R (R Z7169 u108 108) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u1 Z398 1),(R Z5536 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7501 u88 88),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5713 u42 42) u106 106) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1919,(R Z6775 u108 108),Z1919,Z1919⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7706 u88 88),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,(R (R Z4584 u42 42) u106 106)⟩,⟨⟨Z1032,(R Z5990 u28 28),Z1032,Z1032⟩,⟨Z2295,Z6950,Z2295,Z2295⟩,Z3524,(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z6064 u28 28),Z1108,Z1108⟩,⟨Z2347,(R (R Z7000 u28 28) u119 119),Z2347,Z2347⟩,Z3594⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5433 u42 42) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1390,Z6392,Z1390,Z1390⟩,⟨(R u116 Z2649 116),(R (R Z7244 u88 88) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3837⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5583 u93 93) u117 117),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1724,(R Z6616 u108 108),Z1724,Z1724⟩,⟨(R u57 Z3022 57),(R Z7548 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4348⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R (R Z6829 u28 28) u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z7812 u108 108),Z3352,Z3352⟩,(R (R (R Z4758 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5192 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),Z6136,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2426 u43 43),Z7089,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3642⟩,⟨⟨Z292,(R (R (R Z5469 u42 42) u106 106) u117 117),Z292,Z292⟩,⟨(R Z1471 u30 30),Z6440,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2729,Z7314,Z2729,Z2729⟩,Z3877⟩,⟨⟨Z561,Z5631,Z561,Z561⟩,⟨(R u107 Z1793 107),(R Z6708 u119 119),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4420 u93 93)⟩,⟨⟨(R Z913 u84 84),Z5823,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6880 u108 108) u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3424,(R (R Z4862 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5256,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,(R Z6196 u28 28),Z1235,Z1235⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z7124 u88 88) u108 108),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,Z3737⟩,⟨⟨(R u71 Z326 71),(R Z5510 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1577,(R Z6502 u88 88),Z1577,Z1577⟩,⟨Z2842,(R Z7366 u108 108),Z2842,Z2842⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z5671 u42 42) u106 106),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u116 Z1860 116),(R Z6747 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3205 126),(R Z7656 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4560 u42 42) u106 106)⟩,⟨⟨(R Z966 u84 84),Z5958,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6905,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3498,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5290,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1359,Z6272,Z1359,Z1359⟩,⟨(R (R Z2584 u52 52) u58 58),Z7185,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1644 80),(R Z6548 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2954 121),Z7506,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4196⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),Z5727,(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80)⟩,⟨(R Z1923 u117 117),Z6798,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3317,(R (R Z7727 u88 88) u108 108),Z3317,Z3317⟩,Z4624⟩,⟨⟨Z1046,Z5998,Z1046,Z1046⟩,⟨Z2302,(R Z6961 u28 28),Z2302,Z2302⟩,Z3545,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z6086 u108 108),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7019,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3609⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5441,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1426,(R Z6408 u88 88),Z1426,Z1426⟩,⟨(R u116 Z2695 116),(R Z7261 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3859⟩,⟨⟨(R Z515 u43 43),(R (R Z5609 u42 42) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1759 u106 106),Z6632,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z3045 121),(R Z7567 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4368⟩,⟨⟨Z864,(R (R (R Z5775 u42 42) u106 106) u117 117),Z864,Z864⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6835 u88 88) u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3359,(R (R Z7839 u108 108) u119 119),Z3359,Z3359⟩,(R (R Z4803 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5216,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),Z6142,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2432 107),(R Z7097 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5482,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨Z2740,(R Z7333 u28 28),Z2740,Z2740⟩,Z3881⟩,⟨⟨Z575,Z5642,Z575,Z575⟩,⟨Z1814,Z6719,Z1814,Z1814⟩,⟨Z3124,Z7605,Z3124,Z3124⟩,(R Z4455 u117 117)⟩,⟨⟨Z922,(R Z5828 u117 117),Z922,Z922⟩,⟨(R u57 Z2102 57),Z6888,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430,(R (R Z4867 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5264 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1248 57),(R Z6218 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z7139,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,Z3754⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z5517 u93 93) u117 117),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1588,(R Z6512 u88 88),Z1588,Z1588⟩,⟨(R u57 Z2938 57),(R Z7379 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4149 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5691,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,⟨Z3211,(R Z7674 u108 108),Z3211,Z3211⟩,(R (R Z4570 u42 42) u106 106)⟩,⟨⟨Z971,Z5968,Z971,Z971⟩,⟨Z2259,(R Z6913 u108 108),Z2259,Z2259⟩,Z3505,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5302,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1365 u28 28),Z6350,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2611 u118 118),Z7208,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3789⟩,⟨⟨(R u65 Z430 65),(R Z5559 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R (R Z6568 u28 28) u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2958 121),(R Z7513 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z5742,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨(R u104 Z1951 104),Z6806,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,Z4648⟩,⟨⟨(R Z1072 u117 117),Z6008,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,Z3563,(R Z5119 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5168 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z6108,Z1129,Z1129⟩,⟨(R u126 Z2377 126),Z7040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5457,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6414,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7274 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1764 u106 106),(R Z6652 u119 119),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7581 u88 88),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4390 u93 93)⟩,⟨⟨Z877,(R (R Z5781 u42 42) u106 106),Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z6842 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378,(R (R Z4828 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5229 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z6154 u108 108),Z1193,Z1193⟩,⟨(R u107 Z2439 107),(R Z7106 u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3665⟩,⟨⟨(R u7 Z306 7),Z5487,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1560,(R Z6478 u108 108),Z1560,Z1560⟩,⟨(R u62 Z2777 62),(R Z7347 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨(R u80 Z583 80),(R (R Z5653 u42 42) u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1827,Z6728,Z1827,Z1827⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7627 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4486⟩,⟨⟨Z938,Z5837,Z938,Z938⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6892,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443,Z4903⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5271 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1296 26),Z6244,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2535 121),Z7152,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩,⟨⟨Z387,(R Z5530 u93 93),Z387,Z387⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z6524 u88 88),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u57 Z2942 57),(R Z7491 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5709 u42 42) u106 106),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1895,(R Z6768 u88 88),Z1895,Z1895⟩,⟨(R Z3233 u64 64),(R (R (R Z7696 u28 28) u88 88) u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R (R Z4575 u42 42) u106 106) u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5980,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6922 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3517,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5309 u117 117),Z162,Z162⟩,⟨Z1373,(R Z6360 u88 88),Z1373,Z1373⟩,⟨Z2631,Z7220,Z2631,Z2631⟩,Z3806⟩,⟨⟨(R u14 Z441 14),(R Z5564 u93 93),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u65 Z1689 65),Z6580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2962 121),(R (R Z7518 u88 88) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4248⟩,⟨⟨(R u1 Z819 1),(R (R Z5761 u42 42) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 Z1961 104),Z6812,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3326,(R (R Z7763 u28 28) u108 108),Z3326,Z3326⟩,(R Z4660 u117 117)⟩,⟨⟨Z1076,(R Z6028 u119 119),Z1076,Z1076⟩,⟨Z2319,(R Z6983 u88 88),Z2319,Z2319⟩,Z3570,(R Z5126 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5142 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z6056,Z1088,Z1088⟩,⟨Z2344,(R Z6992 u28 28),Z2344,Z2344⟩,Z3589⟩,⟨⟨Z182,(R Z5425 u93 93),Z182,Z182⟩,⟨Z1384,Z6380,Z1384,Z1384⟩,⟨(R u116 Z2642 116),Z7232,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z5579 u93 93),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1704 65),Z6602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3018,Z7533,Z3018,Z3018⟩,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u65 Z840 65),(R (R Z5767 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6822,Z1977,Z1977⟩,⟨Z3339,(R Z7783 u108 108),Z3339,Z3339⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5176 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R Z6130 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2404,Z7082,Z2404,Z2404⟩,Z3632⟩,⟨⟨(R u14 Z261 14),(R (R Z5466 u42 42) u106 106),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1464,Z6428,Z1464,Z1464⟩,⟨Z2723,Z7308,Z2723,Z2723⟩,Z3874⟩,⟨⟨Z548,Z5627,Z548,Z548⟩,⟨Z1788,(R Z6690 u108 108),Z1788,Z1788⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩,(R Z4404 u93 93)⟩,⟨⟨Z897,Z5817,Z897,Z897⟩,⟨(R u104 Z2067 104),(R Z6865 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3388,(R (R Z4849 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u56 56),Z6188,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7120 u88 88),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3729⟩,⟨⟨(R u7 Z315 7),(R Z5504 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1569,(R (R Z6496 u28 28) u88 88),Z1569,Z1569⟩,⟨(R u62 Z2792 62),(R Z7356 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4042⟩,⟨⟨(R u14 Z609 14),(R (R Z5666 u42 42) u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u104 Z1851 104),Z6742,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7646 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4552⟩,⟨⟨Z956,(R Z5871 u117 117),Z956,Z956⟩,⟨(R u107 Z2235 107),Z6898,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3456,(R (R (R Z5063 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5286,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,Z6260,Z1352,Z1352⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6538 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2949 121),(R Z7502 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5715 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z6794,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7708 u88 88) u108 108),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,(R (R Z4586 u42 42) u106 106)⟩,⟨⟨Z1038,(R Z5992 u28 28),Z1038,Z1038⟩,⟨Z2297,Z6952,Z2297,Z2297⟩,Z3525,(R (R Z5107 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,Z6068,Z1110,Z1110⟩,⟨Z2348,Z7002,Z2348,Z2348⟩,Z3595⟩,⟨⟨(R Z191 u84 84),Z5435,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1391,(R Z6400 u119 119),Z1391,Z1391⟩,⟨(R Z2665 u119 119),(R Z7251 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3841⟩,⟨⟨Z493,(R Z5586 u93 93),Z493,Z493⟩,⟨Z1728,Z6618,Z1728,Z1728⟩,⟨(R u57 Z3029 57),(R Z7553 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5772 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z6831 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R (R Z7814 u108 108) u119 119),Z3353,Z3353⟩,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),Z6138,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2427 u43 43),(R Z7091 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3644⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5471 u42 42) u106 106),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1472 u30 30),(R Z6448 u119 119),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2731,(R Z7322 u28 28),Z2731,Z2731⟩,Z3878⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5636,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u107 Z1799 107),Z6713,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7596 u28 28) u119 119),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4429 u42 42) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5824 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z6884,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,Z3425,(R (R Z4863 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5257,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6200,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R Z7128 u28 28),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3739⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1579,(R Z6506 u88 88),Z1579,Z1579⟩,⟨(R Z2848 u56 56),Z7367,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5683 u117 117),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6750,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u126 Z3206 126),Z7660,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4562 u42 42) u106 106)⟩,⟨⟨(R Z967 u84 84),Z5960,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6906 u88 88),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3500,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5292,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1360,(R Z6280 u108 108),Z1360,Z1360⟩,⟨(R (R Z2586 u52 52) u58 58),Z7203,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3784⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6554 u28 28) u108 108),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2955 121),(R Z7508 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),Z5732,(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80)⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨Z3318,(R (R (R Z7729 u88 88) u108 108) u119 119),Z3318,Z3318⟩,(R Z4636 u117 117)⟩,⟨⟨Z1047,Z6000,Z1047,Z1047⟩,⟨Z2304,Z6964,Z2304,Z2304⟩,Z3546,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5165 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6090,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u62 Z2362 62),(R Z7023 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3610⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5444 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,(R Z6410 u28 28),Z1427,Z1427⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7262,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3860⟩,⟨⟨(R Z517 u43 43),(R (R Z5610 u42 42) u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1760 u106 106),(R Z6638 u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R Z4382 u42 42) u93 93) u106 106)⟩,⟨⟨(R u26 Z866 26),(R (R Z5777 u42 42) u106 106),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6839 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3372,(R (R Z7850 u108 108) u119 119),Z3372,Z3372⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5221,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z6144,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2433 107),Z7099,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651⟩,⟨⟨(R Z298 u78 78),Z5483,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1554,Z6468,Z1554,Z1554⟩,⟨Z2741,Z7337,Z2741,Z2741⟩,Z3882⟩,⟨⟨(R u80 Z577 80),(R Z5648 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1818,(R Z6720 u88 88),Z1818,Z1818⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7608 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4468⟩,⟨⟨Z926,Z5831,Z926,Z926⟩,⟨(R (R Z2105 u42 42) u43 43),Z6889,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3433,Z4877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),Z6224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z7146,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3755⟩,⟨⟨(R u7 Z335 7),(R Z5519 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1597,(R (R Z6518 u88 88) u108 108),Z1597,Z1597⟩,⟨(R u57 Z2939 57),(R Z7384 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩,⟨⟨(R u14 Z657 14),Z5700,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1888,(R Z6760 u108 108),Z1888,Z1888⟩,⟨Z3229,(R Z7682 u108 108),Z3229,Z3229⟩,(R (R Z4571 u42 42) u106 106)⟩,⟨⟨Z973,Z5974,Z973,Z973⟩,⟨Z2260,Z6918,Z2260,Z2260⟩,Z3506,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨Z1369,Z6352,Z1369,Z1369⟩,⟨Z2613,Z7209,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u65 Z431 65),(R Z5560 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1668 1),Z6572,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2959 121),(R Z7514 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4230⟩,⟨⟨Z811,(R Z5743 u117 117),Z811,Z811⟩,⟨(R u104 Z1952 104),(R Z6808 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3322,(R (R Z7744 u28 28) u108 108),Z3322,Z3322⟩,Z4650⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6014 u108 108),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2313,Z6976,Z2313,Z2313⟩,Z3564,(R Z5122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5170 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z6114,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2382 126),Z7047,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3615⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5458,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6416,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7279 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3864⟩,⟨⟨(R u107 Z529 107),(R (R Z5615 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1765,(R Z6658 u108 108),Z1765,Z1765⟩,⟨(R u121 Z3057 121),(R Z7582 u88 88),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u26 Z878 26),(R (R Z5782 u42 42) u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u71 Z2021 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382,Z4830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5231 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z6160,Z1196,Z1196⟩,⟨Z2441,(R Z7107 u88 88),Z2441,Z2441⟩,Z3668⟩,⟨⟨(R u7 Z308 7),Z5488,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1563,(R Z6480 u108 108),Z1563,Z1563⟩,⟨(R u62 Z2780 62),(R (R Z7349 u88 88) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u80 Z584 80),Z5655,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1833,Z6734,Z1833,Z1833⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7629 u108 108) u119 119),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4515 u42 42) u106 106)⟩,⟨⟨Z940,(R Z5848 u117 117),Z940,Z940⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5272 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6246,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),Z7155,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨(R u1 Z389 1),(R Z5531 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z6530 u88 88) u119 119),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u57 Z2944 57),Z7494,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5710 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,(R Z6769 u28 28),Z1897,Z1897⟩,⟨(R Z3234 u64 64),(R Z7699 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R (R Z4576 u42 42) u106 106) u117 117)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5984,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2265 u42 42) u43 43),Z6926,(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,Z3519,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨Z163,Z5312,Z163,Z163⟩,⟨Z1374,(R Z6362 u28 28),Z1374,Z1374⟩,⟨Z2632,Z7221,Z2632,Z2632⟩,Z3818⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z5565 u93 93),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u65 Z1692 65),(R Z6586 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2963 121),(R Z7522 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4252⟩,⟨⟨(R u1 Z823 1),(R (R Z5762 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1963 104),(R Z6814 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3327,(R (R (R Z7765 u28 28) u108 108) u119 119),Z3327,Z3327⟩,Z4666⟩,⟨⟨Z1077,Z6030,Z1077,Z1077⟩,⟨Z2320,(R Z6985 u88 88),Z2320,Z2320⟩,Z3572,(R (R (R Z5128 u42 42) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,(R Z6060 u88 88),Z1089,Z1089⟩,⟨Z2345,(R Z6995 u28 28),Z2345,Z2345⟩,Z3591⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5427 u93 93) u117 117),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1388,(R Z6386 u108 108),Z1388,Z1388⟩,⟨(R u116 Z2643 116),(R Z7234 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5580 u93 93),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1706,Z6608,Z1706,Z1706⟩,⟨(R u57 Z3019 57),Z7539,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4340⟩,⟨⟨(R u65 Z843 65),(R (R Z5768 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z6823,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,(R Z7791 u108 108),Z3341,Z3341⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5188 u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),(R Z6132 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2417,Z7083,Z2417,Z2417⟩,Z3633⟩,⟨⟨(R u14 Z267 14),(R (R Z5467 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1469 u30 30),(R Z6434 u108 108),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2725,(R Z7309 u88 88),Z2725,Z2725⟩,Z3875⟩,⟨⟨Z550,(R Z5628 u117 117),Z550,Z550⟩,⟨(R Z1790 u43 43),(R (R Z6698 u108 108) u119 119),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5818,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6870 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3390,(R (R Z4860 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5248 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1206 u56 56),(R Z6190 u88 88),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7121 u88 88),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3733⟩,⟨⟨(R u7 Z317 7),(R Z5505 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1572,(R Z6498 u88 88),Z1572,Z1572⟩,⟨Z2836,(R (R Z7358 u28 28) u108 108),Z2836,Z2836⟩,(R Z4121 u84 84)⟩,⟨⟨Z615,(R (R (R Z5668 u42 42) u106 106) u117 117),Z615,Z615⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6744 u108 108),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u126 Z3198 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4558 u42 42) u106 106)⟩,⟨⟨Z961,Z5954,Z961,Z961⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6900 u119 119),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3458,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5287,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,Z6264,Z1353,Z1353⟩,⟨(R (R Z2581 u52 52) u58 58),Z7182,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3778⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1635 80),(R Z6542 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2952 121),Z7503,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5716 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1921 u117 117),(R Z6795 u88 88),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z3260 u128 128),(R (R Z7714 u88 88) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R (R Z4587 u42 42) u106 106)⟩,⟨⟨Z1041,Z5994,Z1041,Z1041⟩,⟨Z2299,Z6953,Z2299,Z2299⟩,Z3531,(R (R Z5109 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1119,Z6076,Z1119,Z1119⟩,⟨(R u62 Z2351 62),Z7003,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3596⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z5437,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1392,Z6404,Z1392,Z1392⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7253 u28 28) u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩,⟨⟨Z499,(R (R Z5588 u42 42) u106 106),Z499,Z499⟩,⟨(R Z1734 u42 42),Z6620,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z3031 57),(R Z7561 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4362⟩,⟨⟨(R u65 Z854 65),(R (R Z5773 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z6832 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,(R Z7827 u108 108),Z3355,Z3355⟩,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5212 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z6139,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2428 107),Z7095,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3645⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5472 u42 42) u106 106),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u126 Z1541 126),(R Z6452 u88 88),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2732,Z7326,Z2732,Z2732⟩,Z3879⟩,⟨⟨(R u80 Z573 80),(R Z5639 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u107 Z1805 107),Z6717,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z3106 116),Z7599,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4431 u42 42) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5826,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,Z3427,(R (R (R Z4864 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5258 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6208,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u80 Z2484 80),(R Z7131 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3741⟩,⟨⟨(R u71 Z329 71),(R Z5513 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1584,(R Z6508 u88 88),Z1584,Z1584⟩,⟨(R Z2849 u56 56),Z7370,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4132 u84 84)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z5685,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,⟨(R u126 Z3209 126),(R Z7663 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R Z968 u84 84),Z5962,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6910,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3501,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5296,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1363 u28 28),Z6284,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2590 116),(R Z7204 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,(R Z6560 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2956 121),(R Z7511 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),(R Z5739 u117 117),(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨Z1931,Z6800,Z1931,Z1931⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩,Z4644⟩,⟨⟨Z1049,Z6004,Z1049,Z1049⟩,⟨Z2306,Z6965,Z2306,Z2306⟩,Z3547,(R (R Z5114 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5166 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1127 u118 118),Z6092,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7031 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3611⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5454 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1430,(R Z6411 u28 28),Z1430,Z1430⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7265,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3861⟩,⟨⟨(R Z518 u43 43),(R (R Z5611 u42 42) u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1761,Z6642,Z1761,Z1761⟩,⟨(R u121 Z3048 121),Z7572,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4383 u42 42) u93 93) u106 106)⟩,⟨⟨(R u26 Z873 26),(R (R Z5778 u42 42) u106 106),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6840 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3373,(R (R (R Z4816 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5225 u42 42) u93 93) u106 106),Z35,Z35⟩,⟨(R (R Z1177 u88 88) u119 119),Z6146,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2435,Z7100,Z2435,Z2435⟩,Z3661⟩,⟨⟨(R u7 Z302 7),(R Z5484 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1557,Z6470,Z1557,Z1557⟩,⟨Z2744,(R Z7339 u108 108),Z2744,Z2744⟩,Z3883⟩,⟨⟨(R u80 Z578 80),(R Z5649 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1820,Z6725,Z1820,Z1820⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4474 u42 42) u106 106)⟩,⟨⟨Z932,(R Z5833 u117 117),Z932,Z932⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6890 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3434,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5269 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1277 121),(R Z6232 u119 119),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),(R Z7148 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6520 u88 88) u108 108),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2940 57),(R Z7392 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4151 u42 42) u84 84) u106 106)⟩,⟨⟨(R u14 Z659 14),(R Z5703 u117 117),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1893,Z6765,Z1893,Z1893⟩,⟨Z3231,(R (R Z7691 u28 28) u88 88),Z3231,Z3231⟩,(R (R Z4572 u42 42) u106 106)⟩,⟨⟨Z976,Z5976,Z976,Z976⟩,⟨Z2261,Z6920,Z2261,Z2261⟩,Z3509,(R (R (R Z5092 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨Z160,Z5306,Z160,Z160⟩,⟨Z1370,Z6356,Z1370,Z1370⟩,⟨Z2626,(R Z7211 u108 108),Z2626,Z2626⟩,Z3803⟩,⟨⟨Z436,(R Z5561 u93 93),Z436,Z436⟩,⟨(R u1 Z1672 1),Z6576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2960 121),(R Z7515 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5748 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1954 104),Z6810,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3323,(R (R Z7750 u28 28) u108 108),Z3323,Z3323⟩,Z4654⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6020,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2316,(R Z6978 u108 108),Z2316,Z2316⟩,Z3566,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5171 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z6118,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2388 126),(R Z7058 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5460 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6418,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7287 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3866⟩,⟨⟨(R u107 Z535 107),(R (R Z5616 u42 42) u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1768,(R Z6660 u108 108),Z1768,Z1768⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7584 u88 88) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4394 u93 93)⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z6847 u28 28) u119 119),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3384,Z4832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5233 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R Z6168 u119 119),Z1199,Z1199⟩,⟨(R u107 Z2444 107),Z7110,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3703⟩,⟨⟨(R u7 Z309 7),(R Z5495 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1564,Z6484,Z1564,Z1564⟩,⟨(R u62 Z2781 62),(R Z7353 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z3934 u42 42) u106 106)⟩,⟨⟨(R u80 Z589 80),(R Z5659 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u104 Z1845 104),Z6735,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7633 u28 28) u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4516 u42 42) u106 106)⟩,⟨⟨Z941,Z5856,Z941,Z941⟩,⟨(R u107 Z2226 107),Z6894,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6248,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R Z7159 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5532 u42 42) u93 93) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R (R Z6532 u88 88) u119 119),Z1606,Z1606⟩,⟨(R u57 Z2946 57),Z7495,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5711 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1899,Z6772,Z1899,Z1899⟩,⟨(R Z3235 u64 64),(R (R Z7701 u88 88) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4582 u42 42) u106 106)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5986 u88 88),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6946,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3521,(R Z5100 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5418 u93 93),Z164,Z164⟩,⟨Z1375,(R Z6364 u28 28),Z1375,Z1375⟩,⟨(R Z2634 u52 52),(R Z7223 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5573 u93 93) u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u65 Z1698 65),(R Z6588 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2964 121),(R Z7525 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z825 1),(R (R Z5763 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1965 104),(R Z6818 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩,Z4671⟩,⟨⟨Z1079,Z6032,Z1079,Z1079⟩,⟨Z2334,(R Z6986 u88 88),Z2334,Z2334⟩,Z3574,(R (R Z5134 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),(R Z6062 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2346,(R (R Z6997 u28 28) u108 108),Z2346,Z2346⟩,Z3593⟩,⟨⟨(R Z189 u72 72),(R Z5429 u93 93),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1389,Z6390,Z1389,Z1389⟩,⟨(R u116 Z2647 116),(R Z7242 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3835⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5582 u93 93) u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1712,(R Z6614 u108 108),Z1712,Z1712⟩,⟨(R u57 Z3020 57),(R Z7542 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4347⟩,⟨⟨(R u65 Z849 65),(R (R Z5769 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6825 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7800,Z3351,Z3351⟩,(R Z4755 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5189 u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),Z6134,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2423 u43 43),(R Z7084 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3639⟩,⟨⟨Z270,(R (R Z5468 u42 42) u106 106),Z270,Z270⟩,⟨(R Z1470 u30 30),(R Z6436 u108 108),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2726,(R Z7310 u28 28),Z2726,Z2726⟩,Z3876⟩,⟨⟨Z555,Z5630,Z555,Z555⟩,⟨(R Z1791 u43 43),(R (R Z6700 u108 108) u119 119),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7593 u28 28) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4418 u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5821,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6878 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3422,(R (R Z4861 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5254 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1207 u56 56),(R Z6192 u88 88),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z7122 u88 88),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3735⟩,⟨⟨(R u71 Z325 71),Z5508,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1574,(R Z6500 u88 88),Z1574,Z1574⟩,⟨Z2839,Z7364,Z2839,Z2839⟩,(R Z4122 u84 84)⟩,⟨⟨Z625,(R (R Z5670 u42 42) u106 106),Z625,Z625⟩,⟨(R u104 Z1857 104),Z6745,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3199 126),Z7654,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4559 u42 42) u106 106)⟩,⟨⟨(R Z964 u84 84),Z5956,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6903,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3489,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5288 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z6268,Z1358,Z1358⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7184 u108 108),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3780⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1638 80),(R Z6546 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2953 121),Z7505,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4187 u84 84)⟩,⟨⟨(R u80 Z803 80),Z5726,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1922 u117 117),(R Z6796 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3261 u119 119) u128 128),(R (R Z7719 u88 88) u108 108),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩,(R (R Z4588 u42 42) u106 106)⟩,⟨⟨Z1044,Z5996,Z1044,Z1044⟩,⟨Z2300,(R Z6955 u108 108),Z2300,Z2300⟩,Z3534,(R (R Z5110 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6080,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u62 Z2356 62),Z7016,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3608⟩,⟨⟨Z194,(R Z5439 u117 117),Z194,Z194⟩,⟨Z1393,(R Z6406 u88 88),Z1393,Z1393⟩,⟨(R u116 Z2694 116),Z7259,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩,⟨⟨Z514,(R (R Z5598 u42 42) u106 106),Z514,Z514⟩,⟨(R Z1737 u42 42),(R Z6628 u119 119),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u57 Z3033 57),(R (R Z7563 u108 108) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4364⟩,⟨⟨(R u65 Z856 65),(R (R Z5774 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R Z6833 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,(R Z7837 u108 108),Z3357,Z3357⟩,(R (R Z4774 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),Z6140,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2430,(R Z7096 u88 88),Z2430,Z2430⟩,Z3647⟩,⟨⟨(R Z296 u72 72),Z5481,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z6456 u28 28),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2735,(R Z7328 u108 108),Z2735,Z2735⟩,Z3880⟩,⟨⟨Z574,Z5641,Z574,Z574⟩,⟨(R u107 Z1808 107),Z6718,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7601 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,(R (R Z4432 u42 42) u106 106)⟩,⟨⟨Z917,Z5827,Z917,Z917⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3428,(R (R Z4866 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5262,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6212,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u104 (R u80 Z2489 80) 104),(R (R Z7133 u28 28) u108 108),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3753⟩,⟨⟨(R u71 Z332 71),(R Z5515 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1586,(R Z6510 u88 88),Z1586,Z1586⟩,⟨(R Z2850 u56 56),Z7377,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5686,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1879,(R Z6753 u88 88),Z1879,Z1879⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7669 u108 108),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R (R Z4566 u42 42) u106 106)⟩,⟨⟨Z969,Z5964,Z969,Z969⟩,⟨(R u107 Z2241 107),Z6911,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1364 u28 28),(R Z6292 u119 119),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2602 116),(R Z7205 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3787⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5550 u42 42) u93 93) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),(R (R Z6566 u28 28) u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2957 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4212⟩,⟨⟨(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),Z5741,(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80)⟩,⟨Z1943,(R Z6802 u108 108),Z1943,Z1943⟩,⟨Z3320,(R (R Z7737 u28 28) u108 108),Z3320,Z3320⟩,Z4645⟩,⟨⟨(R Z1070 u93 93),Z6006,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2308,Z6968,Z2308,Z2308⟩,Z3550,(R (R (R Z5117 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5167 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6100 u119 119),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z7033 u108 108) u119 119),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3613⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5456,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1439,(R Z6412 u28 28),Z1439,Z1439⟩,⟨(R u116 Z2700 116),(R Z7268 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3862⟩,⟨⟨(R Z519 u43 43),(R (R Z5612 u42 42) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1762 u106 106),Z6644,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z3055 121),(R (R Z7578 u28 28) u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4384 u42 42) u93 93) u106 106)⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5779 u42 42) u106 106) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2016 71),(R Z6841 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5227 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,Z6148,Z1187,Z1187⟩,⟨(R u107 Z2438 107),Z7101,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩,⟨⟨(R u7 Z304 7),Z5486,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1559,Z6472,Z1559,Z1559⟩,⟨Z2745,(R Z7346 u88 88),Z2745,Z2745⟩,Z3885⟩,⟨⟨Z580,Z5652,Z580,Z580⟩,⟨Z1822,(R Z6727 u108 108),Z1822,Z1822⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7619 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4476 u42 42) u106 106)⟩,⟨⟨Z935,(R Z5834 u117 117),Z935,Z935⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3437,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5270 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6240,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2518 57),(R Z7151 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨(R u7 Z340 7),(R (R Z5528 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z6522 u88 88),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u57 Z2941 57),Z7489,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4152 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5707,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1894,Z6766,Z1894,Z1894⟩,⟨(R Z3232 u64 64),(R (R (R Z7693 u28 28) u88 88) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R Z4574 u42 42) u106 106) u117 117)⟩,⟨⟨Z982,Z5978,Z982,Z982⟩,⟨Z2262,(R Z6921 u88 88),Z2262,Z2262⟩,Z3512,(R Z5094 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5308 u117 117),Z161,Z161⟩,⟨Z1372,(R Z6358 u88 88),Z1372,Z1372⟩,⟨Z2630,(R Z7217 u28 28),Z2630,Z2630⟩,Z3805⟩,⟨⟨Z440,(R (R Z5562 u93 93) u117 117),Z440,Z440⟩,⟨(R u1 Z1674 1),Z6578,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2961 121),(R Z7516 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5749 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,⟨Z3325,(R (R Z7755 u28 28) u108 108),Z3325,Z3325⟩,(R Z4659 u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6026 u119 119),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2318,(R (R Z6982 u28 28) u88 88),Z2318,Z2318⟩,Z3568,(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5172 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z6124,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7062,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3619⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5462,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6424,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7289 u108 108) u119 119),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3868⟩,⟨⟨(R Z540 u79 79),Z5625,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1777,Z6664,Z1777,Z1777⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5785 u42 42) u106 106) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6850,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3385,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5234 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,Z6172,Z1203,Z1203⟩,⟨(R Z2451 u79 79),Z7112,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3706⟩,⟨⟨(R u7 Z310 7),Z5498,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1565,(R Z6492 u119 119),Z1565,Z1565⟩,⟨(R u62 Z2789 62),(R Z7354 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4010 u42 42) u106 106)⟩,⟨⟨(R Z596 u108 108),(R (R Z5664 u42 42) u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u116 Z1847 116),(R Z6737 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z3181 62),(R Z7637 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4528⟩,⟨⟨Z942,(R Z5858 u117 117),Z942,Z942⟩,⟨(R u107 Z2230 107),Z6895,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3452,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5275 u42 42) u106 106),Z87,Z87⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6252 u88 88),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R Z7167 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R u1 Z396 1),(R Z5534 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),(R Z7497 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5712 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1902,Z6773,Z1902,Z1902⟩,⟨Z3256,(R Z7705 u88 88),Z3256,Z3256⟩,(R (R Z4583 u42 42) u106 106)⟩,⟨⟨Z1023,(R Z5988 u88 88),Z1023,Z1023⟩,⟨(R Z2267 u43 43),(R Z6949 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3522,(R Z5101 u84 84)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5421 u42 42) u93 93) u106 106),Z165,Z165⟩,⟨Z1378,Z6366,Z1378,Z1378⟩,⟨(R Z2635 u52 52),(R Z7227 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5576 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),Z6592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7530 u28 28) u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4320⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1968,(R Z6819 u28 28),Z1968,Z1968⟩,⟨Z3333,(R Z7772 u108 108),Z3333,Z3333⟩,(R Z4679 u117 117)⟩,⟨⟨Z1082,Z6048,Z1082,Z1082⟩,⟨Z2336,(R (R Z6988 u88 88) u108 108),Z2336,Z2336⟩,Z3575,(R (R (R Z5138 u42 42) u84 84) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24824 ok24824)
