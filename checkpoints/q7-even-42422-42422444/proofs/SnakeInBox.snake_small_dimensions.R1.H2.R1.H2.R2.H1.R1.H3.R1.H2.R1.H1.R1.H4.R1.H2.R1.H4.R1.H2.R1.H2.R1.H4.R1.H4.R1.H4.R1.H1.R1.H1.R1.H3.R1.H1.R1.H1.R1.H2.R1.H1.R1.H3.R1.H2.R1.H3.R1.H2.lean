import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s17664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026940568519524416) (lf 90117) (lf 90117)) (lf 101166882259080) (lf 5973385289) (lf 100064886702132)) (node (node (lf 1138699) (lf 5682227753418909384712) (lf 1138699) (lf 1138699)) (lf 101717107957927) (lf 131407143526599) (lf 131950724382826)) (node (node (lf 10403111059) (lf 8781316788803793485836) (lf 10403111059) (lf 10403111059)) (lf 125908377247941) (lf 1859763) (lf 126450682724396)) (node (node (lf 4228112407) (lf 972881985465417790) (lf 4228112407) (lf 4228112407)) (lf 981897982156300426) (lf 3162407) (lf 116555346772020))) (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 122060489244826) (lf 1026920777309929479)) (node (node (lf 112159649513604) (lf 675614717875765256) (lf 112159649513604) (lf 112159649513604)) (lf 16711622839) (lf 62129454243913) (lf 7113965596)) (node (node (lf 10256632915856606773254) (lf 7305604288900155785236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 127007486173379) (lf 8121024600) (lf 136347495432236)) (node (node (lf 10805821584) (lf 999917876880851032) (lf 10805821584) (lf 10805821584)) (lf 1695823) (lf 3227973) (lf 954863182198341686))) (node (node (node (lf 1409392645) (lf 9150611993433217990732) (lf 1409392645) (lf 1409392645)) (lf 16040452263) (lf 6376071201) (lf 954873081494143048)) (node (node (lf 1695879) (lf 101164197412872) (lf 1695879) (lf 1695879)) (lf 4362469408) (lf 7584211047) (lf 13422362652)) (node (node (lf 14564139157) (lf 101165136740374) (lf 14564139157) (lf 14564139157)) (lf 48933703852101) (lf 3318163) (lf 900819985864507444)) (node (lf 55528894341157) (lf 16040845519) (lf 3178857) (lf 954863183674900534))) (node (node (node (lf 319495) (lf 136354072559706) (lf 319495) (lf 319495)) (lf 3557187603) (lf 1876069) (lf 15301959780)) (node (node (lf 9731940489) (lf 5534689831825006821388) (lf 9731940489) (lf 9731940489)) (lf 55530505183301) (lf 62129789796432) (lf 16643981340)) (node (node (lf 18143888236565) (lf 101166076264484) (lf 18143888236565) (lf 18143888236565)) (lf 118760746303624) (lf 3293455) (lf 7114063924)) (node (lf 127005875298467) (lf 14698569875) (lf 229387) (lf 1026930672914726976)))) (node (node (node (node (lf 155655) (lf 1117018059967332416) (lf 155655) (lf 155655)) (lf 90068884478223274941366282) (lf 136903762026697) (lf 1138740)) (node (node (lf 614411) (lf 6272523563778688778248) (lf 614411) (lf 614411)) (lf 135802505339063) (lf 135805726941351) (lf 360476)) (node (node (lf 14161240211) (lf 7305631306099873546252) (lf 14161240211) (lf 14161240211)) (lf 8412670172896167502018) (lf 8121147495) (lf 954863182198259756)) (node (node (lf 10805829783) (lf 999906881764573252) (lf 10805829783) (lf 10805829783)) (lf 44535388921925) (lf 3309863) (lf 15435874356))) (node (node (node (lf 1204363) (lf 1117002666804592712) (lf 1204363) (lf 1204363)) (lf 7449468971) (lf 778331) (lf 1035927979182309430)) (node (node (lf 647199) (lf 720650714149552136) (lf 647199) (lf 647199)) (lf 12819259563) (lf 66527500738633) (lf 12214255644)) (node (node (lf 12282224791) (lf 7453205263087864905748) (lf 12282224791) (lf 12282224791)) (lf 1035941177416278150) (lf 136905708208312) (lf 1026937269984591916)) (node (node (lf 2886000675) (lf 972886377069412422) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 3227975) (lf 1035927976698970166))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 6308954144) (lf 109960223342664)) (node (node (lf 7600842271574581133446) (lf 882780300735184904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 3615931174303144902723) (lf 7449927759) (lf 1026932871938015260)) (node (node (lf 14564139145) (lf 7453205266386399789082) (lf 14564139145) (lf 14564139145)) (lf 57729259970569) (lf 3260681) (lf 981884780365135924)) (node (lf 125355399856260) (lf 62127843418185) (lf 3285391) (lf 126456051843126))) (node (node (node (lf 1368199) (lf 136354743648356) (lf 1368199) (lf 1368199)) (lf 1466531) (lf 57181383442468) (lf 16107266160)) (node (node (lf 11879456905) (lf 6124985642184786214924) (lf 11879456905) (lf 11879456905)) (lf 97926090784102505085681668) (lf 1974448) (lf 1117012562409111580)) (node (node (lf 17594132414484) (lf 882806693175001126) (lf 17594132414484) (lf 17594132414484)) (lf 58829174317131) (lf 3227925) (lf 1026930672914726964)) (node (lf 12416508069) (lf 48384216547348) (lf 131950724382748) (lf 112157300195392)))) (node (node (node (node (lf 286739) (lf 116561655005256) (lf 286739) (lf 286739)) (lf 26941055131661) (lf 136354006204616) (lf 9329000500)) (node (node (lf 1663115) (lf 630578721601978376) (lf 1663115) (lf 1663115)) (lf 105015642742935) (lf 1108016365720846502) (lf 136347495268380)) (node (node (lf 29139004465157) (lf 828753600296828940) (lf 29139004465157) (lf 29139004465157)) (lf 8412670172896167501956) (lf 7986798647) (lf 1035927976698888236)) (node (node (lf 12819095707) (lf 999907981276201030) (lf 12819095707) (lf 12819095707)) (lf 43985633099788) (lf 3244331) (lf 1035947767908483124))) (node (node (node (lf 1597587) (lf 954875278302806092) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 6376087631) (lf 524299)) (node (node (lf 1187975) (lf 828753600028393480) (lf 1187975) (lf 1187975)) (lf 4362592311) (lf 13282196226605860028488) (lf 100062672109596)) (node (node (lf 12416458903) (lf 7453277320681902964756) (lf 12416458903) (lf 12416458903)) (lf 48933166964805) (lf 7919747134) (lf 868396)) (node (node (lf 15235063971) (lf 999907975907491910) (lf 15235063971) (lf 15235063971)) (lf 6375989319) (lf 3162443) (lf 900819988146356278))) (node (node (node (lf 10000375941) (lf 9150566961834990714964) (lf 10000375941) (lf 10000375941)) (lf 11216124826914795126800) (lf 6913040483) (lf 112159515033676)) (node (node (lf 3288473613) (lf 891787499989942280) (lf 3288473613) (lf 3288473613)) (lf 15235326147) (lf 1080995317645164718) (lf 1026937269984591900)) (node (node (lf 972878684649324680) (lf 828753601639006240) (lf 972878684649324680) (lf 972878684649324680)) (lf 57730333745161) (lf 3195149) (lf 1080963973643681844)) (node (lf 10847144907794593103878) (lf 101553901283135817486237712) (lf 3187075) (lf 8855419040162426601526))) (node (node (node (lf 9740205138888510980100) (lf 16643981418) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 29140413874196) (lf 15369781412) (lf 1117012562409111559)) (node (node (lf 1543675923) (lf 7010429357724455305228) (lf 1543675923) (lf 1543675923)) (lf 125907571876035) (lf 811091) (lf 126450951569436)) (node (node (lf 1302559) (lf 972878685722574886) (lf 1302559) (lf 1302559)) (lf 58829979607107) (lf 3277079) (lf 954875276826345524)) (node (lf 12416508041) (lf 117112149942421) (lf 116557561364524) (lf 1035944469373550656)))) (node (node (node (node (lf 1106053) (lf 125357748158536) (lf 1106053) (lf 1106053)) (lf 26391299260428) (lf 51683154018330) (lf 900819985864507403)) (node (node (lf 81000833945388945089052676) (lf 666607517010395144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 9076653869361651925142) (lf 62129454243941) (lf 116553870114844)) (node (node (lf 14295408787) (lf 891789697402585100) (lf 14295408787) (lf 14295408787)) (lf 12027736546106405347334) (lf 2039929) (lf 524332)) (node (node (lf 14966841503) (lf 118759604551760) (lf 14966841503) (lf 14966841503)) (lf 13758972100) (lf 3309873) (lf 125351439925300))) (node (node (node (lf 872488965) (lf 136353133035596) (lf 872488965) (lf 872488965)) (lf 11745452199) (lf 122610177917086) (lf 126453166161984)) (node (node (lf 1302667) (lf 8781397851398063046664) (lf 1302667) (lf 1302667)) (lf 35738356162593) (lf 58830449360938) (lf 524316)) (node (node (lf 14564139159) (lf 891794097059708948) (lf 14564139159) (lf 14564139159)) (lf 44535120453641) (lf 3195139) (lf 1035953265466703916)) (node (lf 8338730055520019054755) (lf 14966972619) (lf 3211601) (lf 116560447045686))) (node (node (node (lf 13221666949) (lf 1117009263874359380) (lf 13221666949) (lf 13221666949)) (lf 131953275027600) (lf 15369789635) (lf 1035944471856726100)) (node (node (lf 5435957257) (lf 999873890375827464) (lf 5435957257) (lf 5435957257)) (lf 14161633475) (lf 62129856913489) (lf 15301640220)) (node (node (lf 10404098780955983101962) (lf 87967910199328) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 119310502109321) (lf 3162383) (lf 524340)) (node (lf 12282290339) (lf 14698586323) (lf 9328558108) (lf 9150611981338590085174))) (node (node (node (lf 13490004101) (lf 9150621013826612281444) (lf 13490004101) (lf 13490004101)) (lf 531458844581576742) (lf 61029942616135) (lf 1117018061242564708)) (node (node (lf 10134659219) (lf 666609716033650700) (lf 10134659219) (lf 10134659219)) (lf 125907840344261) (lf 2023651) (lf 4295393324)) (node (node (lf 6375612447) (lf 101166478917674) (lf 6375612447) (lf 6375612447)) (lf 120410416455883) (lf 3195163) (lf 112157300195380)) (node (lf 12416589961) (lf 972894631594852500) (lf 131950724382764) (lf 15435874368))))) (node (node (node (node (node (lf 155653) (lf 1117012562409111616) (lf 155653) (lf 155653)) (lf 1400875) (lf 8120901717) (lf 9328656436)) (node (node (lf 106507) (lf 5903588682303826657288) (lf 106507) (lf 106507)) (lf 101717107957911) (lf 131407143526567) (lf 136348770959466)) (node (node (lf 12013723795) (lf 7305604284502109274124) (lf 12013723795) (lf 12013723795)) (lf 117111747289221) (lf 135255098540210) (lf 7113965612)) (node (node (lf 6375596055) (lf 891820490707484740) (lf 6375596055) (lf 6375596055)) (lf 981896882577490058) (lf 3211559) (lf 1080980466318344244))) (node (node (node (lf 1204359) (lf 8486484168583169130568) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 122060489179290) (lf 1026920777309929483)) (node (node (lf 253969) (lf 5903651732698609958920) (lf 253969) (lf 253969)) (lf 16711622839) (lf 66527500755017) (lf 136347495333916)) (node (node (lf 1252017190627065862) (lf 7453178241490100633620) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 927851487757353094) (lf 136905775325369) (lf 1035937872303685676)) (node (node (lf 1335331) (lf 118759604682840) (lf 1335331) (lf 1335331)) (lf 5436465227) (lf 3342661) (lf 12214337590))) (node (node (node (lf 2483134469) (lf 9150621000632472748108) (lf 2483134469) (lf 2483134469)) (lf 16040583343) (lf 6376005665) (lf 13422878792)) (node (node (lf 1433759) (lf 8781505937789120135176) (lf 1433759) (lf 1433759)) (lf 4765294659) (lf 7449960551) (lf 1026930672914726940)) (node (node (lf 12416458889) (lf 891795194960723990) (lf 12416458889) (lf 12416458889)) (lf 57729796874309) (lf 3178761) (lf 918834384642424884)) (node (lf 55528894275589) (lf 5436465229) (lf 3211625) (lf 8855392018564662329398))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 1499315) (lf 57731139264549) (lf 15435874315)) (node (node (lf 10805715085) (lf 5682263784414951669772) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 1974510) (lf 1026940568519524380)) (node (node (lf 18143888236557) (lf 828755801064947750) (lf 18143888236557) (lf 18143888236557)) (lf 118760746287240) (lf 3326223) (lf 136347495432244)) (node (lf 127005875364007) (lf 1744981) (lf 1138716) (lf 1117002666804314176)))) (node (node (node (node (lf 155659) (lf 1117019159478976576) (lf 155659) (lf 155659)) (lf 10994736874783047434250) (lf 14564368585) (lf 125353386082356)) (node (node (lf 1155211) (lf 6493884492663606050824) (lf 1155211) (lf 1155211)) (lf 101717107859607) (lf 131407143297191) (lf 125351036813340)) (node (node (lf 7748434236364146507923) (lf 7453205258689818394636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7822338331541218279556) (lf 8121147447) (lf 12214255660)) (node (node (lf 12819112095) (lf 1071964475802632260) (lf 12819112095) (lf 12819112095)) (lf 44535388921869) (lf 3326247) (lf 868404))) (node (node (node (lf 1335435) (lf 116561923440716) (lf 1335435) (lf 1335435)) (lf 4228243495) (lf 6376087583) (lf 1116992772475125814)) (node (node (lf 647215) (lf 6272631650169745866760) (lf 647215) (lf 647215)) (lf 12819194011) (lf 66528037642313) (lf 981884780365135900)) (node (node (lf 819742003734659206) (lf 720657309608706068) (lf 819742003734659206) (lf 819742003734659206)) (lf 1035941177349128326) (lf 16711876792) (lf 1035944469373550636)) (node (node (lf 11208532131) (lf 999907975236288582) (lf 11208532131) (lf 11208532131)) (lf 5302214727) (lf 3260743) (lf 7527172402059630149686))) (node (node (node (lf 4630814725) (lf 14227947604) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 6308888608) (lf 109960491778120)) (node (node (lf 1187857) (lf 891787498379329544) (lf 1187857) (lf 1187857)) (lf 13356277955) (lf 7449927727) (lf 1035940071326973980)) (node (node (lf 828750302433935496) (lf 720660608143589402) (lf 828750302433935496) (lf 828750302433935496)) (lf 57730333810761) (lf 3293449) (lf 1026920777309929524)) (node (lf 1368103) (lf 7583965261) (lf 3309935) (lf 131953610063926))) (node (node (node (lf 1630343) (lf 131956831289446) (lf 1630343) (lf 1630343)) (lf 1466515) (lf 55531914428452) (lf 16643981319)) (node (node (lf 11879587985) (lf 6272559594774731063308) (lf 11879587985) (lf 11879587985)) (lf 97926681079912863791333380) (lf 974947) (lf 1035953265466703900)) (node (node (lf 17594132414476) (lf 891813892429758502) (lf 17594132414476) (lf 17594132414476)) (lf 50032947060803) (lf 3162391) (lf 1035937872303685684)) (node (lf 11208532105) (lf 46734747664404) (lf 136348770959388) (lf 1117004865827602496)))) (node (node (node (node (lf 548883) (lf 8412670170690432434248) (lf 548883) (lf 548883)) (lf 24741897609229) (lf 1794139) (lf 131950724382772)) (node (node (lf 1155085) (lf 5682263782215928414216) (lf 1155085) (lf 1155085)) (lf 135801968320663) (lf 1071983720075411622) (lf 100059182432284)) (node (node (lf 46732801187861) (lf 7453250294686092181516) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 16712130791) (lf 100062672109612)) (node (node (lf 14966579355) (lf 108864000032838) (lf 14966579355) (lf 14966579355)) (lf 42336164282380) (lf 3309867) (lf 119853881704500))) (node (node (node (lf 1597603) (lf 9150539935839179931724) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 14967062734) (lf 1138752)) (node (node (lf 1302673) (lf 7305658325498614562824) (lf 1302673) (lf 1302673)) (lf 4362592303) (lf 61030076604459) (lf 1080963973643681820)) (node (node (lf 14563942551) (lf 8781442893991406600212) (lf 14563942551) (lf 14563942551)) (lf 57729259987013) (lf 7919616062) (lf 16643981356)) (node (node (lf 11476983971) (lf 118754235842640) (lf 11476983971) (lf 11476983971)) (lf 7449731143) (lf 3195211) (lf 7822338321638029361206))) (node (node (node (lf 11074117765) (lf 8486529211176512684116) (lf 11074117765) (lf 11074117765)) (lf 11216124835161333678096) (lf 7181475939) (lf 1080976070084001868)) (node (node (lf 5435957261) (lf 8781541966586139164680) (lf 5435957261) (lf 5435957261)) (lf 13624729795) (lf 131957436039342) (lf 1035944469373550620)) (node (node (lf 972878685320429704) (lf 101165807829024) (lf 972878685320429704) (lf 972878685320429704)) (lf 119310502125765) (lf 3244301) (lf 109955995140148)) (node (lf 10847144912192639614982) (lf 1728595) (lf 3219847) (lf 9150566945342316298294))) (node (node (node (lf 9740205138888510980100) (lf 8486529214475047567450) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3557064724) (lf 125909249589412) (lf 1117012563684425818)) (node (node (lf 1812111379) (lf 7231790286609372577804) (lf 1812111379) (lf 1812111379)) (lf 125907840311491) (lf 811059) (lf 1117019159478976540)) (node (node (lf 2214846491) (lf 999900283486847014) (lf 2214846491) (lf 2214846491)) (lf 99739700883462732043010058) (lf 3293463) (lf 13690830900)) (node (lf 12416589989) (lf 119311307415701) (lf 125353654517804) (lf 116555346772032)))) (node (node (node (node (lf 1138821) (lf 126457259802696) (lf 1138821) (lf 1138821)) (lf 1433647) (lf 122610245066955) (lf 900819990360948790)) (node (node (lf 81000834017446539126980612) (lf 666607518621007880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9076626847213796245654) (lf 66527500755045) (lf 119852807651356)) (node (node (lf 14295408773) (lf 8191246158425383026700) (lf 14295408773) (lf 14295408773)) (lf 12027736546106338197510) (lf 66528373178456) (lf 119852807749676)) (node (node (lf 8191210140627843104918) (lf 122058139484240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758972044) (lf 3350935) (lf 1117018059967332404))) (node (node (node (lf 1409359877) (lf 9150566957436944203852) (lf 1409359877) (lf 1409359877)) (lf 12819226795) (lf 14966964382) (lf 131950724382784)) (node (node (lf 1433739) (lf 6494019600652427411464) (lf 1433739) (lf 1433739)) (lf 4362584112) (lf 1957999) (lf 119852807749660)) (node (node (lf 10805747849) (lf 909808493958610964) (lf 10805747849) (lf 10805747849)) (lf 57730333745223) (lf 3227907) (lf 1117018059967332396)) (node (lf 1351717) (lf 16040714443) (lf 3244369) (lf 8043735279319965663286))) (node (node (node (lf 13221798021) (lf 125358956118106) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 15369789603) (lf 1080980468130512980)) (node (node (lf 3288604689) (lf 74773770665992) (lf 3288604689) (lf 3288604689)) (lf 15235375299) (lf 62129856913457) (lf 15435874332)) (node (node (lf 85232590831888008332066826) (lf 828753601907441700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 118760746303684) (lf 3211535) (lf 119852807749684)) (node (lf 15503515811) (lf 14295916739) (lf 109960223064092) (lf 1035927976967716918))) (node (node (node (lf 1187977) (lf 1117018059967381604) (lf 1187977) (lf 1187977)) (lf 531458844581576726) (lf 61029942616103) (lf 126453166194790)) (node (node (lf 10403094675) (lf 7969660049559096819724) (lf 10403094675) (lf 10403094675)) (lf 112713432342661) (lf 2023635) (lf 116553870114860)) (node (node (lf 2080595991) (lf 101166881570864) (lf 2080595991) (lf 2080595991)) (lf 120410282221763) (lf 3244315) (lf 14227767348)) (node (lf 96768164659336) (lf 117112082825364) (lf 136348770959404) (lf 868416))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703936) (lf 286725) (lf 286725)) (lf 58826892337187) (lf 66526426865737) (lf 109960491499572)) (node (node (lf 221195) (lf 6051162634893771505672) (lf 221195) (lf 221195)) (lf 105015777091751) (lf 127008828350631) (lf 100059182366748)) (node (node (lf 14161207443) (lf 7453178237092054122508) (lf 14161207443) (lf 14161207443)) (lf 125907840311429) (lf 2023543) (lf 136347495333932)) (node (node (lf 6375858207) (lf 107764488208452) (lf 6375858207) (lf 6375858207)) (lf 981897982089117834) (lf 3227943) (lf 14630469684))) (node (node (node (lf 1335431) (lf 8486529204579442917448) (lf 1335431) (lf 1335431)) (lf 3154468903) (lf 120410617757850) (lf 1026920779927552054)) (node (node (lf 647185) (lf 7305631303900850290696) (lf 647185) (lf 647185)) (lf 2039993) (lf 66528037642341) (lf 900819985864507420)) (node (node (lf 10671546515) (lf 693635711844433940) (lf 10671546515) (lf 10671546515)) (lf 8486430125394151096454) (lf 16712122584) (lf 13690830892)) (node (node (lf 2617548835) (lf 1071975470918910040) (lf 2617548835) (lf 2617548835)) (lf 5436465223) (lf 3162439) (lf 981884780365217846))) (node (node (node (lf 4630618117) (lf 1117004865827848268) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 5973352481) (lf 1026930675532202056)) (node (node (lf 1695903) (lf 7305793433487435923464) (lf 1695903) (lf 1695903)) (lf 5033730115) (lf 7449960527) (lf 1035937872303685660)) (node (node (lf 14563942537) (lf 82470352060438) (lf 14563942537) (lf 14563942537)) (lf 44535120437257) (lf 3211529) (lf 954863182198259764)) (node (lf 15369281699) (lf 5436465225) (lf 3309929) (lf 119858981978166))) (node (node (node (lf 1122439) (lf 15301689444) (lf 1122439) (lf 1122439)) (lf 12282388643) (lf 57731139018789) (lf 1138794)) (node (node (lf 11879456909) (lf 5903624713299868942348) (lf 11879456909) (lf 11879456909)) (lf 55531042086981) (lf 16175186096) (lf 119853881704476)) (node (node (lf 15944730714125) (lf 828759099599880230) (lf 15944730714125) (lf 15944730714125)) (lf 1663051) (lf 3178773) (lf 954873077803057204)) (node (lf 8486322024707295297670) (lf 48933972254741) (lf 125351036682251) (lf 13690830912)))) (node (node (node (node (lf 286731) (lf 136347495776320) (lf 286731) (lf 286731)) (lf 95668988559498) (lf 16711885013) (lf 125353654517812)) (node (node (lf 1269899) (lf 828739306377019400) (lf 1269899) (lf 1269899)) (lf 135802102669479) (lf 135805189808295) (lf 126450682658844)) (node (node (lf 1220629) (lf 720652911562194956) (lf 1220629) (lf 1220629)) (lf 8412634141899923931268) (lf 974951) (lf 981884780365135916)) (node (node (lf 14966595743) (lf 108863999836230) (lf 14966595743) (lf 14966595743)) (lf 42336231399437) (lf 3162411) (lf 16107044916))) (node (node (node (lf 1597579) (lf 8412670172889455689804) (lf 1597579) (lf 1597579)) (lf 7449468967) (lf 778319) (lf 109960491499584)) (node (node (lf 81605370723245044590002182) (lf 6493992579054663139336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 104465551409306) (lf 13282160193960349040712) (lf 1026920777309929500)) (node (node (lf 14563860629) (lf 828753600833699860) (lf 14563860629) (lf 14563860629)) (lf 1646665) (lf 7449862207) (lf 116555346772012)) (node (node (lf 11476967587) (lf 108858631127110) (lf 11476967587) (lf 11476967587)) (lf 6375989323) (lf 3293511) (lf 109963377180726))) (node (node (node (lf 9463472261) (lf 131955623329876) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 5906235424) (lf 1080973871060746312)) (node (node (lf 1140957193) (lf 7969885227341442498568) (lf 1140957193) (lf 1140957193)) (lf 13624713411) (lf 110620845065368920025317422) (lf 1117004865827602460)) (node (node (lf 972865490509791368) (lf 7453223280784909303834) (lf 972865490509791368) (lf 972865490509791368)) (lf 48933703852041) (lf 3326217) (lf 1035927976698888244)) (node (lf 56628540203047) (lf 5436448785) (lf 3342703) (lf 8412697182392592056374))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (lf 3557179428) (lf 57181383196708) (lf 16644104312)) (node (node (lf 792721505079361672) (lf 6493920523659648335884) (lf 792721505079361672) (lf 792721505079361672)) (lf 97926681115941660810297348) (lf 974931) (lf 125351439925276)) (node (node (lf 15944663597068) (lf 909828290939273254) (lf 15944663597068) (lf 15944663597068)) (lf 58829040083011) (lf 3211543) (lf 109958276907060)) (node (lf 12416589991) (lf 48384216432660) (lf 9328558124) (lf 14227767360)))) (node (node (node (node (lf 548899) (lf 8486457146985404858440) (lf 548899) (lf 548899)) (lf 26941055082509) (lf 52232909840411) (lf 136348770959412)) (node (node (lf 42334217805837) (lf 5903624711100845686792) (lf 42334217805837) (lf 42334217805837)) (lf 7010591510958326464662) (lf 1108012517094375590) (lf 109955995041820)) (node (node (lf 10182836931262867980292) (lf 7453277316283856453644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12027628456416746422278) (lf 16712130743) (lf 109955995140140)) (node (node (lf 12819095703) (lf 1071965575314260038) (lf 12819095703) (lf 12819095703)) (lf 43985633050636) (lf 3211569) (lf 1117012562409111604))) (node (node (node (lf 7158066364012550996100) (lf 125358016593996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819243183) (lf 122610177917086) (lf 125351036977163)) (node (node (lf 1433745) (lf 7453232278088559411208) (lf 1433745) (lf 1433745)) (lf 4362592287) (lf 60480320979018) (lf 1116992771199516700)) (node (node (lf 12416376969) (lf 101165002522644) (lf 12416376969) (lf 12416376969)) (lf 48933703852103) (lf 3162371) (lf 119853881704492)) (node (node (lf 12013887651) (lf 122052770775120) (lf 12013887651) (lf 12013887651)) (lf 7449862223) (lf 3244363) (lf 8412634131997808754742))) (node (node (node (lf 13221601413) (lf 1026937270387376212) (lf 13221601413) (lf 13221601413)) (lf 16174686383) (lf 7181492323) (lf 1117004867103031372)) (node (node (lf 2214731785) (lf 909801896888844296) (lf 2214731785) (lf 2214731785)) (lf 14161600707) (lf 131407076245678) (lf 116555346771996)) (node (node (lf 972878685320413320) (lf 891800692518862880) (lf 972878685320413320) (lf 972878685320413320)) (lf 110514274869385) (lf 3293453) (lf 112155286831156)) (node (lf 10847144912193109417990) (lf 6107603027) (lf 9328492551) (lf 8486529194683838267446))) (node (node (node (lf 1188989884648439812) (lf 1026940568922259546) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1499191) (lf 15369535652) (lf 1035953267949748324)) (node (node (lf 5570207763) (lf 7305577262904345001996) (lf 5570207763) (lf 5570207763)) (lf 125908377182403) (lf 679987) (lf 136347495776284)) (node (node (lf 2214846487) (lf 101166210678822) (lf 2214846487) (lf 2214846487)) (lf 99740291179273090748661770) (lf 3326231) (lf 1026932871938015284)) (node (lf 11879620745) (lf 118761551708356) (lf 126453166161964) (lf 14630469696)))) (node (node (node (node (lf 1204357) (lf 13422641224) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 122610245001371) (lf 954863182198259719)) (node (node (lf 79174300680324) (lf 7305586267904576503816) (lf 79174300680324) (lf 79174300680324)) (lf 9076653869361651826838) (lf 57731273498697) (lf 125351036878876)) (node (node (lf 116558232961156) (lf 891789699013197836) (lf 116558232961156) (lf 116558232961156)) (lf 127007083520195) (lf 8121139304) (lf 125351036977196)) (node (node (lf 1318945) (lf 12348883024) (lf 1318945) (lf 1318945)) (lf 112713499443340) (lf 3178821) (lf 136347495776308))) (node (node (node (lf 2483101701) (lf 8486529206778466173004) (lf 2483101701) (lf 2483101701)) (lf 16040452267) (lf 122610177917086) (lf 918844284475113544)) (node (node (lf 1695883) (lf 891813890416492552) (lf 1695883) (lf 1695883)) (lf 4362584096) (lf 62129856929895) (lf 125351036977180)) (node (node (lf 14563942549) (lf 81370840432660) (lf 14563942549) (lf 14563942549)) (lf 48933166964745) (lf 3252619) (lf 1117019159478976556)) (node (lf 29140078338083) (lf 14966972615) (lf 3342673) (lf 8412670160794827784246))) (node (node (node (lf 73735) (lf 126458467762266) (lf 73735) (lf 73735)) (lf 3691421747) (lf 15504007363) (lf 1117009265149542484)) (node (node (lf 5436088337) (lf 972852293282758664) (lf 5436088337) (lf 5436088337)) (lf 1613893) (lf 62129856716849) (lf 868380)) (node (node (lf 10404368998033136959498) (lf 828755800930730020) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 110514207752328) (lf 3244303) (lf 125351036977204)) (node (lf 15503581351) (lf 14295916691) (lf 109960491499548) (lf 1116992771199942710))) (node (node (node (lf 13490069641) (lf 1117019159479009382) (lf 13490069641) (lf 13490069641)) (lf 531454995955236886) (lf 57731273252903) (lf 1080990363735162982)) (node (node (lf 12013707411) (lf 8191020978444014092300) (lf 12013707411) (lf 12013707411)) (lf 125908377215173) (lf 2023603) (lf 426028)) (node (node (lf 4228112411) (lf 882809992917844030) (lf 4228112411) (lf 4228112411)) (lf 8043708269824413548682) (lf 3277083) (lf 1026937269984591924)) (node (lf 101166211170440) (lf 118761551593620) (lf 100059182432263) (lf 16107044928))))) (node (node (node (node (node (lf 548869) (lf 125351439925312) (lf 548869) (lf 548869)) (lf 10994466657705893576714) (lf 8120901705) (lf 112159514787892)) (node (node (lf 352267) (lf 6124949611188743929864) (lf 352267) (lf 352267)) (lf 105015777091735) (lf 135805726941383) (lf 116553870049308)) (node (node (lf 12013756563) (lf 693631313797922828) (lf 12013756563) (lf 12013756563)) (lf 125908377182341) (lf 991351) (lf 900819985864507436)) (node (node (lf 10805829787) (lf 972885284000301124) (lf 10805829787) (lf 10805829787)) (lf 1679437) (lf 3260711) (lf 15301640244))) (node (node (node (lf 1597575) (lf 1035937872572366920) (lf 1597575) (lf 1597575)) (lf 4228243499) (lf 1826911) (lf 1035927976698888199)) (node (node (lf 385035) (lf 720650712538939400) (lf 385035) (lf 385035)) (lf 1466523) (lf 62129454227529) (lf 954863182198259740)) (node (node (lf 12282159251) (lf 7305631310497920057364) (lf 12282159251) (lf 12282159251)) (lf 1035937878814244998) (lf 16712122552) (lf 14227767340)) (node (node (lf 2885984291) (lf 122058139566174) (lf 2885984291) (lf 2885984291)) (lf 6376005711) (lf 3211591) (lf 1026920777310011446))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 35737416622125) (lf 6308954192) (lf 1035937874786959432)) (node (node (lf 1695919) (lf 882780299124572168) (lf 1695919) (lf 1695919)) (lf 5033746499) (lf 7449960495) (lf 1117002666804314140)) (node (node (lf 14564139169) (lf 7305631313796454940698) (lf 14564139169) (lf 14564139169)) (lf 57730333745221) (lf 3227913) (lf 12214255668)) (node (lf 15369281669) (lf 5436448841) (lf 3342697) (lf 125356540198966))) (node (node (node (lf 1237127) (lf 131956697071716) (lf 1237127) (lf 1237127)) (lf 12282388627) (lf 57181383442500) (lf 16107044875)) (node (node (lf 10805715081) (lf 6051198665889813790732) (lf 10805715081) (lf 10805715081)) (lf 55530505150469) (lf 16175186096) (lf 1080983764853276700)) (node (node (lf 18143888187405) (lf 855785095410728998) (lf 18143888187405) (lf 18143888187405)) (lf 50033081294923) (lf 3195157) (lf 13422362676)) (node (lf 11879637157) (lf 48384216547396) (lf 126453166161948) (lf 1026932871938015296)))) (node (node (node (node (lf 548875) (lf 8486421118188385828936) (lf 548875) (lf 548875)) (lf 26941055131685) (lf 16711885001) (lf 126453166161972)) (node (node (lf 1400971) (lf 630578719991365640) (lf 1400971) (lf 1400971)) (lf 135802102669463) (lf 1108016365720846534) (lf 7113900060)) (node (node (lf 29139004465171) (lf 7453223273088327909388) (lf 29139004465171) (lf 29139004465171)) (lf 8412670170696942895236) (lf 974903) (lf 1026920777309929516)) (node (node (lf 10671579287) (lf 972886383511928902) (lf 10671579287) (lf 10671579287)) (lf 44535388872717) (lf 3195179) (lf 16643981364))) (node (node (node (lf 1335443) (lf 8486457149184428113996) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 778271) (lf 112159514787904)) (node (node (lf 1187979) (lf 6272640657369000624136) (lf 1187979) (lf 1187979)) (lf 1564735) (lf 13282196226605860044872) (lf 1035927976698888220)) (node (node (lf 10805764233) (lf 6494019607249497178132) (lf 10805764233) (lf 10805764233)) (lf 44535120453701) (lf 7919747166) (lf 15301640236)) (node (node (lf 12013838499) (lf 972886378143219782) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 3342663) (lf 8486403093894271664182))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 11215908654132681342992) (lf 1859683) (lf 13691347020)) (node (node (lf 2214731789) (lf 8191246156226359771144) (lf 2214731789) (lf 2214731789)) (lf 14161584323) (lf 132507192058031) (lf 14227767324)) (node (node (lf 972878685320429716) (lf 828753601236353050) (lf 972878685320429716) (lf 972878685320429716)) (lf 57729796874249) (lf 3178765) (lf 100062672109620)) (node (lf 10846928735012479320070) (lf 7583965257) (lf 3252619) (lf 8486484158687564480566))) (node (node (node (lf 1188959098322862084) (lf 16107044970) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3557179412) (lf 15369781444) (lf 16644137080)) (node (node (lf 1204243) (lf 828743704692031500) (lf 1204243) (lf 1204243)) (lf 117111478853827) (lf 974899) (lf 1117018059967332380)) (node (node (lf 17594132365324) (lf 101166210482214) (lf 17594132365324) (lf 17594132365324)) (lf 58829979623499) (lf 3227927) (lf 1080973869248479284)) (node (lf 11879637129) (lf 119311307530437) (lf 109960491499564) (lf 1026937269984591936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119860189937736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 24741830492172) (lf 51683154083914) (lf 900819985864507399)) (node (node (lf 80999653353768227677749252) (lf 7305577260705321746440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 9076653869361651925158) (lf 1108016365720617126) (lf 112155286732828)) (node (node (lf 10182981046450943836164) (lf 101164465651724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 98531217785703672605851654) (lf 16577781943) (lf 116553870213164)) (node (node (lf 14966579351) (lf 111063023091786) (lf 14966579351) (lf 14966579351)) (lf 112713566560397) (lf 3244337) (lf 1035953265466703924))) (node (node (node (lf 1089541) (lf 131955086458956) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 14967062686) (lf 125353654517824)) (node (node (lf 1695889) (lf 747672310303211528) (lf 1695889) (lf 1695889)) (lf 105015575691422) (lf 60480320978986) (lf 116553870213148)) (node (node (lf 14563860617) (lf 891794095449096212) (lf 14563860617) (lf 14563860617)) (lf 57729796874311) (lf 3187075) (lf 1117012562409111596)) (node (lf 15235113123) (lf 13893198023) (lf 3178833) (lf 8486421108292781178934))) (node (node (node (lf 11074183301) (lf 9150611997831264501844) (lf 11074183301) (lf 11074183301)) (lf 16174686353) (lf 15504023779) (lf 14228217940)) (node (node (lf 3288473609) (lf 972852292208951304) (lf 3288473609) (lf 3288473609)) (lf 15235342531) (lf 1974385) (lf 14630469660)) (node (node (lf 1269787) (lf 891800694129475616) (lf 1269787) (lf 1269787)) (lf 119310502125705) (lf 3326221) (lf 116553870213172)) (node (lf 88859811120685952352403462) (lf 6107586627) (lf 9328492572) (lf 1026920777712959542))) (node (node (node (lf 1188989885118226438) (lf 9150612001129799385178) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 34638307581975) (lf 1892455) (lf 1080989264223535204)) (node (node (lf 1812127763) (lf 7453151215494289850380) (lf 1812127763) (lf 1812127763)) (lf 117111747322053) (lf 64877763379250) (lf 100059182432300)) (node (node (lf 4228128799) (lf 1071957877524906022) (lf 4228128799) (lf 4228128799)) (lf 99740291233317385788735498) (lf 3162395) (lf 1035940071326974004)) (node (lf 12416491657) (lf 118761551708308) (lf 9329000492) (lf 15301640256)))) (node (node (node (node (lf 1335429) (lf 131954818023496) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 122060489244874) (lf 954863182198259723)) (node (node (lf 918813498284261508) (lf 675614716265152520) (lf 918813498284261508) (lf 918813498284261508)) (lf 1515703) (lf 66528037642343) (lf 126450682724380)) (node (node (lf 1237015) (lf 909804095912099852) (lf 1237015) (lf 1237015)) (lf 127007486189767) (lf 8121139288) (lf 7114063916)) (node (node (lf 4362346525) (lf 130854232637520) (lf 4362346525) (lf 4362346525)) (lf 13758922892) (lf 3195205) (lf 900819985864589366))) (node (node (node (lf 4630585349) (lf 1026932872340865100) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 6376071249) (lf 954873081225707592)) (node (node (lf 1302663) (lf 101164197216264) (lf 1302663) (lf 1302663)) (lf 35738289045536) (lf 7584211051) (lf 126450682822684)) (node (node (lf 14563844233) (lf 828753600967917590) (lf 14563844233) (lf 14563844233)) (lf 57729259986953) (lf 3260675) (lf 136347495776300)) (node (lf 55528894275619) (lf 16040714439) (lf 3318163) (lf 8486457137089800208438))) (node (node (node (lf 188423) (lf 131956025983066) (lf 188423) (lf 188423)) (lf 3557187619) (lf 15504007331) (lf 14630871130)) (node (node (lf 5436219409) (lf 999873891047030792) (lf 5436219409) (lf 5436219409)) (lf 55530505150531) (lf 62129454063665) (lf 16107044892)) (node (node (lf 14698111123) (lf 909828290805055524) (lf 14698111123) (lf 14698111123)) (lf 972888033719779464) (lf 3260687) (lf 126450682822708)) (node (lf 15503646887) (lf 14698569923) (lf 112159514787868) (lf 13422362688))) (node (node (node (lf 1646729) (lf 5460866824533992112136) (lf 1646729) (lf 1646729)) (lf 105015777091763) (lf 61029808136231) (lf 1117019160754192486)) (node (node (lf 14161191059) (lf 666609717644263436) (lf 14161191059) (lf 14161191059)) (lf 125907571875973) (lf 1859795) (lf 125351036878892)) (node (node (lf 6375596059) (lf 104465953325118) (lf 6375596059) (lf 6375596059)) (lf 927853687049044106) (lf 3293467) (lf 1035944469373550644)) (node (lf 101166882275464) (lf 1777753) (lf 100059182432267) (lf 16643981376))))))
set_option maxRecDepth 524288 in
private def p17664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c54ac19f02d52a4e22984b8952301842d68a1f1402157400681d0951f02241d785c6951b0b2c1a983229517015404f4a898aa2169a543c2c7067e2a0a542c03f01ae0d240384a83862e2a06527807094ff136423c84cc835f140c0d7803508b2072253ec29f025529ee0c082770241082610781a7041129e624084870a050b5e16b82d50a05282604382271411280e50181d094ef00e41a2838f00e228a6514809894af019c52b4a7584521572539c41302b927260cc89c894e30b0c18a40f981f204aa537c3bd065529b610f847b09b613324e4c243139129ae1de832894d30b2c533c3bd064529961c7809894c7048c00bc9d1002d29861658322947b171c51e4a5f87ca045a52ec2cb065529160d781c89483151c0384a3785860c5a51ac24304a30efc0644209843a09441044a338b0a16ea50bca170aa528b62a38076942f151c03742d185960c3a167c2d1059e140a14ec243056d034612e826c808703440218215142d0a5614a84fd0539285e0418a1693fb01844fe4a0f80c2283a2d4c0cf0b51286e0448a348a6f018c29b49d5844228b21bbc08906ed174e1158a448ba30eb450d45cf82ea28da2e6c3a51481172e1a689d480eb017403a407180ba01c20acc08502b1073e03081ce8137020c04d4209810e08220adc08502b50576042815c862f018c18b40978106025a1bac08906e90c5603183148637018c18d431980c60c620e9c06103a5075e03081d683ab01840ea412380be048a090c05f02410dce04483728133020c04c420b810e082a29dc5cf0a7515a62e785688b8f174451945358ba214d22d8c5d10b61166e2cd85cc8b8b166c2e345bd8b3616f22d1c59b0b4516fe2df85ca8b3f16fc2e245398ba614e229fc5d30b3d005e29f80168a7714ec00b45398a72005a29ac535002d27ee03089fa941b03dc02f8a0c925305cc49449df811e277a1bec09106f9028604580a0937f01a44df437f81220dfa1c1c0910705079603481e4841b023c106432580d60c92095c0670255027e045809e813b022c04e432780d60c9a194c06b0651296e2898524939f0b4c4e749b980d226e2494c08501e605840ac490b9216058c0b088f69217242c0b289288b2b088406d82b9049d163e2ca858e865701ac1954589831a10ea2bfc57f0b1115de2e8857694b303ec01a4a57831203222afc1270215074603081d0815b157c0564a5580c209dc5074a5384aa0322528c4dd07a1293e2d28542949b15e42d34a4b800601be02e806e941f283c05649fb844a27ea2d9c5d30b651566047823101910e06048838080e7017405685590ba2150c039800513f928e602e8a38942b02b450a8122947328e418a438581220e12524c06904660322522c17d010a2912523c277140d291607b8277142128ee51d83849487151c2c84a3581ae0eac51a4a3f874601741638a3e9483017451fc339062d28f62db83d09477009c0644a39800e01c22b1c563015928de02e812286ef12cc1bb4a35867e14f602e853c9467156405649fd93fa074250cc277143128be02e8a2e9463151c2cb407780ba01da517c03d00dd28b615c8252943308ac503c05d143216fc2c481cf002200145034a1980ba152c2b98a18941f283c0ea4587802e02b42c385388b2716fc2c94a2b846e13522d0c5cf0b4116be2cd85ae8aff16fc2bf455b8ab602b2504c0ad14120562514c5470aa5081e0438206944f16f42cd85568aab164c2df8554943b022c0728a1c8b9302b42e480708ac315840564a25853e0a5a511c2b1057528861e084388b0303842c0458d8ba216322c2c5cf0b09151e2e785469423017c50842518b1e165412845518ba6154250ec0530139284e2e9858e941f284c2c2468d80c228722d4c17302c602b404c85590ba2153a2c0c08b009a02722a0c68d0d3e070437545378b02162429b85410a8616b4507455d8aba02b229ec0ad0ab2157429b853d0a8616a4507ca0f00e5287e2e785a8943b06a40e84a1b858e0c6a50cc06f0006048250bc097049e15442cac5d30b29284650880ac8adf173c2b74a158ade284e2e7855c9423157c4e881208b3315042cc4a0f800e0c5a2b5c5d10ad527e603780ad0b9327e42a1457d8b9215f2501ca030b0128360bd8120941717442c045798ba615e22d2c5d10b4928262bc85878ba6156a2b8c5710b92161a503c12100de28162b58a038ba2150a2b3c5d30acd273604889cc940315042c449ff88a612d24fec589015a15042b049fb8352073a4fcc5d10ab127de286853093eb141c28e49f385ee0fd2223c3cf088d27c616e839e93df1424251851a93db141c29949eb848a0aea151c2a30a5127a60d78034823f047c0a649e7833e0af24f2c50f0a65278e03f836093c30424083850293bf08e410649dd8a1e0ac413c49db803a00c418549d9877a271a21bc2d3086d275e04883b705a60e1246bc9d711ae0cdc46649d793aa236c19d88ca93ab0d2c19a88d0864701ac19149d38b5627462e48570836302f40608034835f06bc0d88502939f01ac1db8322939b0ee41c249cb89c613a411b89c9878203224e3c18d0869271628985289387030c0d049c181d6096221bc091076e0df2219c437018a10ca4dfc48b137126f6201884c87bb142c28f43db87b60f7401a49bb8a3e13bc136476f88161dba4dcc1b3047207924dbc4070f59) (ReplayFast.packedGroup 6 0x250e06c8ae092730ecc53f48cd80c2233249bc17f164524760698a64923308d457748dd81a629da46dc0db13a90dde1d783768ba3018c2e8437387460dca2b6c1930ad9126624c8ac8853b066414e48d588fe14da462c3c1047a032245bc3bd151922a61318296914f0a9429548a18a26227e1528526913b22840e9489981ae14da07cc0f902a9165610785948a6f228429b489183522c7a447c2e515c916a628182cf08be00d21b9c2c507120dca2bac1b313bd012e025834308ca0baa2b6c3b9087105060ca82b680ab015404e40cf8a121472060c25d09ed009e23f8b2a8033019c03280270032227444f40198032009c0338339067e251205fc58303a1009e00c8141126e16a444c80270182051c4548141003224dc2d48899004e02fc060c14701e201a403288d5116e229c1d582c702ea048c2ba85af063611f446d40278182009c1bf85a9118a226449b8147028203c40328387072e223c44888a702ea059c06785510ad9224644c85a9126e051c05f88a8911f226400c8065111e0cdc44848d182ea036c50a456d8ada048a462c8c5113300640a0803b0b5224dc0a3889901aa03c403788cb8a8615ac2e7489986720cfc4ac45cb8306048a00cc5cb00d6237400c88990b9500660a38018914b07cc23840198b960064035895500d60d3c4ab4019817e00642e5814100d62634033806b128603c406a803b065a16a403785450ace045c1f1893880330504058806b0032059c452809d123122960a085cb069e059c035891d0162006404e45cb80ca01ac45e85cb114a232c05fc443017d233604381a90a71033e02080cf0131172e03580650b96051c46645cb80d601942e588ca91930c0456383fa918f11f410f80db15220c6c0078015165923160358065118e234446248c7918e232419788da91a3232c1a188d0918f0cdc46349a989820ac44fb4939854a104249bc065126e24e44d488be927324dc19c8a82926f019403588bd11bb24e44c6444d833e113246bc0d7043e171c50a85431495225e2a1806e8b5301ac03285a90b96225c44c88ca912f0cec19e88da8b5316a449b88988b5301ac03288d711b905062d48141112d26b60d489fc927b07041394937867e0ce44d9468d844a1a3244bc897113301ac44c489786720cfc19e89b28b530504035806511ae2344035806511ae2374035806511ae0cd446d4141912e24f449b85a900ca050446045a980ca0cdc2d44937927a24dc44b493d912e01ac0a0893d131a26a619f899c927b01ac19c8939869e264a49bc06b00ca050445e489b89de09ba44cc899069a0d3c4d7489993520d444d6489780d6019444c8897126e0d3c49c489991320ce419f893c9133019444d8898918f0ccc463494788ae11c22d4c141117d125e04285a88927125c27c84929213003c18d49039206251c0b289089207059c0b089029147141c2974439883a10e244ac1a51659224e0bd8af291070f541f348819102225443f816311252206440888302ca228a440c16702c2220256bcad700e12a0e0358065117a0cdc460489b80d6019444d8337112d228600a800515052276035806700ca228419b889c915301ac03288a9066e229205fc0bf16712cf601f807105d62cee29f854495132a2404c4b3980d6019446f89b1069e233a46fc339066e237a59bca2f0a8607342e34b358a7e0ba205fc0c1017e10ea2b8c1d70ae204824f2c2b113c92cce12281fa966301ac0348b2f88ae125251cc5490b560ce451c4b2d843e27f229bc53703a12cae11681d0948329042dd45b587460e241b982e90b4216d2594c3bf06492c9e05b80b509a92c96166837c964710540ae4b21883a10da58fc22503ad2c760d9820c96370eec58cc2db06fd2c5e2298466962b0b8425484669627062c56d4b118a0e146a587c45708dd2c36228846685ff10a420b42f185e20bfc01a4b0b85620af2050c05501412c264b1896d096625da501ca0300e12c1e203851e8a23144422a84f687930f242704b058a26149a581c2c70b0d2c06122821886d70974137436786ce0dac2c34aff88a611a257ec40315452bee048808d07b21092543c3ab150d2be620183dc920f059c0b0890695ef281409041b7898627da0dac1b5036e140a57ac087043a1582579c0f714292bc611581850ab92bbe0758aed83160322575c0eb15d306340644ae7877e0ca2236c49d08d92b96229846a92670e2c1c488f29263092c15d492f926224cc259892e95032a0418a4ae381c623e2570c3a506722b7e5408318841312cc1044add80720e2c04c4a5f8092297a56dc08f0476032256cc0f101ee238a56bc5390a89285602f8a149487290c1034ad580b600d2569c1a70426081a568c45d0a2e140a2c7c21d049e163c1034acf89ba094a566c18f020204aa560c3b715812b2e04a8394886310c4262852e959311442344ac789fe11ba562c3d913e52b0e1ec83f495830b4c1924abf8382085a188c4f308d50c26184802106212af602a8397059a0c2a55dc52509f211c255cc3d907ed2ade1ec83fa956b100c28f4ab385fa0ff254ec50715392ac612e82b104f52abe0e28034955b0b741fa4aab85fa11ba554c45b006910662148418954f01fc1b14aa58a0e147a551c3e909da147a550c45b08b200d254fc3d9083d2a761ff851e9537044c0b64a998112021c5494a97810a)) (q (ReplayFast.packedGroup 6 0x1cae59188768e53070457f471395fa131a37ec3ff06c118fe5a284f196ca0e12263c3651702131a1c0cb650701131e0d789d706ca1e1c5a28385077621045c28b230f210b963ba8b8510821dda13dc4f504e106be13d86cf09e209ec04882e516be06bc1bd863f0df613a450e84c7073d1476160851d04311bee23a8471060a2aa22f2c507160d13c613d836509e21fcc5c087ee8a3b059c13944f1833e1bea1f4c2dd154d0afe25d84490a5a0afc273427b89e209ec1f485e50a391af652d868b89c628ac27445e586ca0a8436e8b850d521b6c39c80d08a3b0fa455a86e0897322942934401837611c21f4c2e504f602445af81af156a13c408984b906ca0fa41b2811305421e8c12e87fb04e22e140dd89470ff10fa640687e308020fa45c284f510161ce413844b989e22ad413d811305ca02445af81af06ca0dac345851d0bca0ffc200852509fa145425c87b08a3b27dc0cf851c8d171ccc150870a8bcb067c089851d82d220f41f444f185ca02445af827b035e292c3c5837906ca138c27484bb046e12d426a84f1128e28744f841af85f20e7c23785810a022bbc03581ae898f0c1455744c588ae145c5b741af85f20e7c237847509fe13e402981ae84f72ad428e82e504f61af42628b830d7909ee55a851d05ca09ec37684c58d421a3c37a81c10d160b74274839f048a024c10c427b956a14745c1869d0dde179415086ad04ba143c1588b0b169e09ec13782bb098e131407888d08df72df416046f187ba1a4a365cb6b09691b2607284e68a3b14743648afd0d96044c4d986d506d61c4a36ac1c114fd1b2e15088708d9314741b286c917021b2c089836506d61f645c28b690fa91b2e1b28b810d960a8440446cb84c60d9436584b9822609cc13784f30972080c109820f15360aec0ab86d3855e0ab2365c2a10e751b2657e851d8a3a1b2c3a786c90ec11b2e55a82a10f39147628e8b8306ca1d745c0874b0d932dac5a746b784ae294a28ec36517021472150c515054114761b28b850f2e145c28e879b05430a84293451d8a32147234cc1df1449147655a879a85cb0b9428e86990daa2d6c1b28b850da61adc3688b4506fe0eec42046b786ca1b545c286d316b627fc25d84930396077c35b86fb0d4d147658d82e50a3a1cb441880950f0221540e08b7d04310d6e283851f07fe0d6a28ecb1b05ca0d945ad851d0d920d945c286f10d9607044ff84bb0dfa025458046fd96b620bc4198b3f16ca2c62365cb5b10ae214c3f78b6506fe0b6416d8ad1167e1b2c3de46f186ca2e0439446c997021df228ec6c90a0e2e1437e872b012a0e4c37882dd0a3e14741ff834706b6204a395c82d105e07044ff826d0976097424981df0f651bf65c287290e5627fc25d84930e2e072c0ef87090df709744ee46f1838227fc10c84bb0dd7091427346c98df61dc43be809508a627fc25d84c30efe0e4c58a82dd0eca139c24981ef06b90b9637e82e50db91a2e23584f108a20f9c37883ff14b50b9658d82e4891f2e1437942e58dfa2ad43458b5b06ca1b2417286bd0dde2e145b286eb06fe144c16c82db15a2123c35686cb89762d3a364cb5b06ca1b343648b6513fe2e141bf84bb0d960b6c59f468b86ca2e043454779838203423b9c93d154a0f945724703968a0dfc1dd8841170a1a7a172c2e515260e4c109888e8dfb2c6c37e870306ca044c3988773012a0e4c17288648ee724f441f470386ca1c0c3b987788dfb1bf458dcb4516cd1cf65c2873c90872e144214841928e124c0f384e68e7306ec4a346fd8e721bf241ec3d302ae108239ccafd0e72044c1b2883d012a2a6c1c8816f02ae10841e9844507d120f61b28b85127a21045b4883c8e73044c1b28b810e762e145b487388dfb2dfc37e877386ca1dcc04a839305ba11bc23a8b1b03762c0658084e6970b115426184b496ff2dfc5c1c36517032dac4ff4b7f8eba1dd437f8095152a055c21082d916cd2df612284e89153145c4544a39947208325bdc095042d1de638187990ef20b945bcc09507252dde3818779012a05aa5bac053013d2dce0cf82c096e3067c58545098a12147a5b7c1df09292db608983ea857f091415f4b6b8976138a5b4ca5b07fe27525b3c37f16cb0eec2714b63855e0aea5b0c1bb04d92d7e1f0815f084126ce1b587d687d726cc1f54b5d954a1bd2551c11315452b461318ad096b70b4c1db837e8f770ac43dd4b59943e0c52151c51505452d5e08c855e96ab031415b4a5981220fd41fb82cd14b12d461668b5096a70ffc5564b118952101c5884649803219225a8c40d07e927ce20589f296972d2c3ce4ab58a0e2ad25a7c50f056214c25a6caf90e952d2e549879a96930b6c1c24b4585b62d1251cc23114712d1e17c8b0e968b0b342374b4382ae29925a0c19f02dd0f5608983d507d51e4e5918792967f144c2474b39880e2042595c19f08912c8e1ea82fe963f037c51e40f981f2054a57ec11315f927c64f883e695e7044c1b54af182260fa2577c2f906b92b86279826e959f061c0644a83822609ba53fc11304e529de20084030d8d18fe00c863e94cb067c0b44a4b88021d9a51cc23d09c9282607d811c93ef1004201882093bf061c0d049d587d226ce27a826e935f2c443b1495982fa2822067c49b019d255e06c8a388b6b0b142da495581be2b3a4a2c06115e1) (ReplayFast.packedGroup 6 0x1bce20188468de312a43a946ef87fe0f72376c2f707311bae0e084688d97100c393445d853e07f21fdc1c104e609b408684f30d960fea18ec51703be117418e84948dbb09e415d81cb1665148620189bb1106119429046cd812228ea294c2a50a511b2e16e846a8c7f0ac43eb45338c7e14ca128c06b04a11b2624e8ac88d8f0b5c19546bd8a0e26f428f46b58a0a14ba351c50d10351a86124824701591a7e5a2869d87720dfa34cc1ad0c1513b600f803306150f9e28f84ed07cd1a5e3478aa48d2b071c23a469184ba142c13c468f93ee2ce442746498032190a31fc4290f0909a6134826b0069182e118820c8bb7071c23945a983d2149a2aac51703be115c248454186de2e1228ec5170d31146e24a8491077e0c8a25ac2af096913ae1808b0e896b12fc25a84eb0a6111b61318b630559113e125851c8703092c5b942e183760a9e22b847284e3085413941af860211ba0b6c4290a65026e04d816d0701026e04d81af02da113c43889d7154a0b842a0416d835e05b41ec82a70842055c04d8b1b04e21d84350819f16ed09c61ec842102ae09c4376868f0382034415086b0854f05b40d78379081a1af2138c46d07b2201c153871f038209c4279846b081a2ab2236ca65054f04342068ab882db06bc04d83d90842055c153816d108a1bd440681b90e7d05b60d7809b07b210840ab82a7154a0ffc55c810d0dba29940b687e9012a1c7a153c09b035e0f644f9864906f20dec5af8091054e146c181803504d211b43cc879d16221db2236c2dd07b211b44388541880e2072236c46d07062a9443d873f0ef21f72236caa510f61cfc414887d038211b228dc1af01360f6421083d907f60e7c04983f507fe04340ab816d16b90a9e1ec8301161e0fec1cf8051013a02d407284d509cd026e15381af089e026a247c42910b5113e5b2838505b22d42153c1af07b2026c1538b5116cd0a9e0d783d90842026c153836508ce144c281844f0d95119e1bc868a88bf07bc24944018fa60ac440143838a2e117c281409b9706026a16dc05101ca027204dc2db013618fc434435b8476083217fc0c716a90b6e1b282db013618fc5c0878685b72e0c04d82db0c7e1b6216dc09b05b60e0c16682d906b606ba16dc1af05b6026c1b289ff0976114c20082ff091e0b7417b84670c1611aa247c48f073d0bfe1b283d305fe1fd2247c3fb00a21b2404e440186ca27fc25d819f0dd60b021adc3f507f60ffc086816885b7026c16d838085cb0e7c2c0835c85b706bc4eb863f05b60b8617b835a85b7179440c40cf821a0daa04dc1af07b210840ab809b019e0b6c5ad8365168a0dfc1dd884110861cf417081b9091d0b6e0d780cf01360c04587836505ca0b6c24742e586022c3c170cb8510150b6e18083d907f604345a18420857f116c0e28470819f026c0d780cf06020f6454e83f482d3226c28f40cf8136033c0d783d916be05a45ad83650e05033e0d78b5f0136033c1ec8169968a0dfc55283ff07ea2ae4183810d036209cc22d8400819f06bc1ec84210136055c06783650df1033e5ad846106ca2d141bf8a9507760b944208095170a1c0204dc1af07b21084067816906ca0afc16d89f301361a4436381c10dde27fc24e84bb0de6034435a81df139e124a04dc7ff06ca0f64210838702ae27fc5498229152a2994086811107ee0fec1ff82dd089a2b9406981c115a6155404d42db857e06bc1ec8421019e05a416d86cd0d22070457282dd05c20fd420586c685b706bc1ec82bf019e0d9416d87eb0e4202541c982dd05c20fd420587e285b706bc067836507b210840ab8738857f033c434416982ae0d9438286a30f361d8c5a5819f02d205ac086821307f60b7457241b9812a2a52067c1af057e146c16d81af07b210841b285db0db22a9454980cf07fe080c1fa82dd06062b9452c81bb0a8209a40ed845f03710b6e1ec89f305b616a41ec8a9d07ea0b7458b8ae50c1712a40e087148b5317943f042db87b210840ab82db14c9146e0d78a9d16b60f641fa8ab9059a01644f1830c85b7043454e83f6857f06bc1ec82bf0d3a114c28382db13e61a54254851b16a6119a16dc365170a1a7c4ff84bb08a61a5c16d8b150d290b6e5ad849309ce077c0f786fd0de10afe0d783d908420b6c15f89f30ea61d742548407135d0afe1ec842102ae2d7c0488365033e299408683f707f60ffc18182f707ba16a415f89fe8b53182c3b4874b13de098c2d4879685b7055c1b286f9033e2a5453286ff021a0b6c4ff46f98eaa1be404a839302da0b7408683fa8dff1dd404a86fe8bb700644f985da8e73067c532810d07ee0ffc224886913fe14b415e473586d61cd41ee45a98a2e16a239ac10d07fe0fda394c3d90dc7016c02b83fa85b70fdc1ff82be835f0b6c42581af0dc61ca439a89d708ae210423783bb05e60e1239ac2db06ca2e144244729968a0e0a371cb830dc51b9613182ac8dc7211c16dc1af0dc60b6c1b286e486230c4413646e596461b92371c2db035e18fc1b28b8116461b8a377c6910e521bba396c4c30a1a14ba395c1df11511c4e0e089ba85b706bc31f82db035e1cac08983650e2624f459187348e570d943c94713964621d2263c16507250b6e0d7863f0e26131c0d7811306ca2e044eb83650e562d941c282db170a1cb425d8ae109691cb659f8b2310e5))) (q (q (ReplayFast.packedGroup 6 0x22c014801b0c2604742f4809508b912d62f182e102d202ec057808f011a19941b7825909a212d437244d18bc60e1c268806d093e101432c862915e6179a268c5ed0c06092c31e4405817602e4047808d056e0ab412d8b61128d0f560ef81fe85c301b41ea86810ca20b842558b470c950f5604583d50ca6101432682f9073d10160b4865b0bc601b425184050cfa220c22b82dd08dd0f5603684ab0bba127c05d80af04b2134412583d48bbb01b424f84ab0be617d2268c62f0c722d1c31643d58c9e01b42f185df093e12ac0b480bd01760244014801b011e04741ea84d10cb2179c089892e87ab115c2ee8b4708de190416e83d48bbf17ac30345dd8bba2d1c2ef45f38e4a2d1c2f742e180da1a0424f867a82d30b840b485fb0c590b860b4806d095618ea0b4c39d0bc601b4048808b0be6043417084ab0c26194c34085f90bd20dbc04a81690696247a170c5f3021a0e742f180bb015e0244045808f04b20b8430986530d0217e42f4836f012a2454489820f04e50b8603685e3093e19142f685ef0bea09cc17e82e08c8b0e74125863d011e0234137893104b61b4a31ec0910116184430385d906de025448a45f38c7a01b42f985e9095617722f9c5e30c7a01b41ce86450be612ac33445f38c9a092c2f9463d88162aca2f9c63d0c960b041b7819d0be5191603685f9095617bc2fdc07f0bf5139603684e50c8a128c33a45e38cbe01b457d86370c122bec2f18aa30cad191e16082450fd2139a31bc4030cad185603684a9095619da307c06d0c9a129432245fb88161f8a28ac06d0a2a19dc24f86748a2b145403645f38122022c046890b0be625240b389048be70244045808d1216248a1cec301073917ae0368613094a12ac24f860d0c0a2d1c307452980da18dc252863a8a2b126c252867c89cb01b4254849b0c8d131603685f9094a17ca036c06d0cdd125605e80b9012202343b2406d80da02f4016832b00da02f401683230a26103c294445d822623da036c655092a01b400d802b098a145c0ef8b2f03921172262c4e50cfe139434184c50ca912c601c84b1108617142a644e5854a02ec05c808f011a17ec28a852689730eac5814495892a0a8425c86830cfe1316047808d0dca0abc0db44b9892a13142f544958bd61254047808d0c2a139415684fd0a0212e2315c9031081125624a8615817602e415b421390f2084c442820f1115084e10882131159125624a84e58c2a17aa24ac5eb0c56139424a865d0c7113962f5862b017a02ec24a84d50cba139433c465d817602f426a802b03ca19744394679817602f426a867d0c5219ec25f82b11185197623e887c892b115c28984950b52251a315c615011e023415684fd0a02149c0fb84708c2b18ac047808d0c2a0ab428084708c2b06ec06886148bd717ac32ac66f017602e4047808d054a17ee29384fd111117ae15086830cf20244045801b005617ac2fd883f039219741cd86548cbb02440458095121e223c1b788750cb921f605d80bd09aa02ec01581e5012222d4047887d117211e433d4889856e0ab243ec8af096622e23b6c0bd0ed921ee0ef84950a020a5a2e8c5d1149a24da43cc8891156085445d487595f619ca439c8d308f622ca438c261021e09ba432c41d138d074e0d281d290c313cc136485b80ea293c3f9485781a61fcc1c58a8890ab06043a946dd81b21e5a287c25d0a1e0ac406881bb0db9106e3c884e28663012419842d985b2106c1c2485386020fd23c8c3c10f21010e15c82210085093e1278a2e81c30f64131815f16ad013602680e081ff03ec07f8420909708ac0ea484587662352421c0cd00e1210647a892702c6248241fc6790bf6070430a483d8486134a04bc039012d20ce07b81228b470ee4592424f9462093a2c7c1a7041e163a2abc5a30aad20c6429840310f120be1db82d3065520b654883171053003c00a89fc90330b3434e427980be018413e40bf919a02fa00bc27d04f2017c00b481387460f4213cc27904fa0604091437d87720df2406c05b0ea9202e10f88989013037c52845c980ba17223b8c03b01e6058406a815b0ee201c2025c38900951fce1d582c7062919b6079817302b519260c1812086630b0c19883e505d1190e06b80708033006454e866d0032103c3244019803201ac03283610c851fae27d84208fd312ec45147e385fa0d8a3eec2fd161d1f6611e81b504191e7611189548f37018459b436781120d9a3ccc1750ea51e5e1a2803f00e1173e4ab833913a2173c0098003150109c613882c08f2711bc15f82f08f2308dc57545db84ce099428b8b3108ae0c7417885db0dfd0e76045809107391e16046809108490a6e093829a8f03095426784e6860b0c1434a477788ae145c0ef851a81c3038404f42f588b20bd42374307860e1a5214cc29503ce11c428084f905311dd631c84a30c59051e0a3814503f91dc62bc85448edb02e421d44898912140a3b4c97d131214b44c5475581221d523b2c43b08451d8e02d846e8ec3011448e4755859a00d23a9c0f102451d3e21488608e7f090c26a473d877a0c9239dc50f15611ce64c089a10a5a2692393c6ff052d1c164d888df13691c0e19b834f11791bfe13286fe8e03065c0a946ff84ce00d237ec06111ad03f607e80ff0a051be616583268d9b0eec36644b7846a0ada22ac455096d) (ReplayFast.packedGroup 6 0x23b447c85d311ca0e9406e85cf0b7d192e0ca85e711d1191647c85d311ca0e9406e819511d208ac2f380108ba723e41d2819511d2050c0c3818b10fe238c47880d90ba516fe2df887e8c83281403b4123832a23a431e88fd06a201dc2a185470ad6251409188f08c730654474806102e227e404288e3031e064431c463d832a23a40b881970332238431dca1911e118e619e88f08c5b29cc1c24625905e23da309c34f0c5906560ca861a8b2b036c06b824f91ca050c43f4195818623bc0f881e910fe239c31c854b0b320654478824f11c2062447285950c25093e47781f1032a189447e863b0ad6093c472818715b2172a0cac63b0ad6048e0b881950322238456c81228c77150c31c862884a7088c129463991fe186c06280d7150a01dc4798351067e18de47d8a8d11e918560ca81910c2a2382317c34f01b218b61d385c88c4b06640c686248c53180443f4625849e239230dc61111d9093e308824e8c2b2834471424f818623b443f88f10572088406a82c911ce093c1078613963a23aa308c1ed11dd094e26d82528c1f07b40a544e591f62a3447944cd93fa171c002889688bb01ac00d80c915b608fc11a88eb11d223b404381a9099a035c59684e5069e23e2217c22d077a0edc47e88f911ee0d3c06c842f08b918362458609877e0caa303c33f08fa2272302c0eb14ad180e0f785ad11d918060f888ee8b37137c05c4571865a0d2419282cb11e5012e162804a899b006c23e847b11ea28d448041d7847223ac043823311da0904480805f0436031c06180df075213742b1855b0b3615e426684b30a5a23dc47e843d082610744718ad902b900460c0805f04ee15c42ae8a110b0a00440eb4571801600342b845f989ba2c7a2fbc8e1052223c22fac44511f517ce21d88fc8be323dc41788f4840f087410782068bc7060c0bc88e111ca04bc2f1887e8517169414289bf137223d423b831902730cfc47f40e991de07a4473406580ca03a40644131810e089c2ae406780ce01e4145807d826223ba03cc13911dd019e47c813500ce0e941d183a911ea23dc480809105a620bc4e7807d0a2e122c03c87268517055414588e910fe09d405283a111f605541478283050e23c447c83a5069a23d403b86c70a8611dc505884a80fb0e8404883a5074e0ea447a88fd12020b4c191807d139117be477828b11d10b3e1678ad48bdb23bc14588e08bd70cdc47f45e9826e23ea2f3c47d11fd178e2cb88ed01be00f403885430b4a0b8448083bb0fe623da2efc0e715c621fc2cb803d0ba9177601e8a868bb304ac47045d78022073a2eac0d900e1050e0a188ee8b7f07e447745ad862a23fa2cbc339066a21fc0a288fa8b230a2c477458b8d8e23d216cc3b905b10a1614288ee8a53021c4d6402788fe0ecc50f8585062e005600a802682930524477452181be08b419c88448a2b10744eb44e588f61a342c5859b09ca12cc0e588f689cb29b4268c3a911f1131623d835b096b021c04288eb0556238a1adc21f13fa068c0d4835b11d5072e23d80a902e223e418a88f500d60edc16989d7096a23c40e58adb11d61a342c585bd10120e1c1bf44b5830a05f447e841d11c5072e12281cb096a238c0b9817b11ca2384073813103fd12d620e84af885e23f2236c001001a280a22ec089074601ca202c18d077a10ea1c9c38716b50dc603b887e867b291c4704315862a1e7423c83370446137406f83a500c60dc418b85ad143e167c2df84ad095e24e454c833d0ab90dc626e822301be11e419b83a500c6003c18c85ad143e167c2ae84af067b0ad421789ec862b11e419b83a50b2e287c18c42e191da088c06f8339108a23a413ec27d059307a4477427d91fe11e4473803d12850986477824b826a04e443f833d11f506761d288f882d305a409888e482d305cc56688e282b3009c47a411f8e2e100c390411d823a24ec1c688f8823b0e3c1c488f681ef036452080b8817b016408e40b98712204a045ca2707a10206009831480db03dc2a7857702b100b646c833f1355006e040802d00da006c28c839d0d2d00b608f806d010202f405d802d0172135404584e7048a0aec158861b094618a205cc02d00da006c0408b0f05ba10142f686010c0a176430383dd06962b2a016c081003600b43bb811f010202f405d808f011a1354273824508da022e3ba806c810301fc00d802d017a020403686371549020617e840b161e0cac1af401b80da19842f1801b0102022c2f885210bd9022e00d808100da198430486370e25006e00d802b039201b42f186610952126c048808f09ca17bc30287790382192c30d826d04e62b9414f81df04be0984024895b12ba257c1128371017d020600d802b0392178c330809100fe102c37680b90bda175c39288710bee0dbc54989ff04520204048808b011a09cc4878165129902062f186610bee0dbc22985d5010211940df81c3040e16441b0853b06260f5c16440b98bc6198404886ed003600ac0e480b9015e022c01481690c0e18442ec809506de0e4c232890e82d3102c03f81c104e60434170411f82d214a40b4806d0cd2129430686150c1e01fc28a80bb015e006c01584c50392096412581fb0396077c312825d0a160f74160826f07fe0674086811f04f90b860d0814d82aa29f40a641698bc605a417084b50d020dbc2fc865b0122)) (q (ReplayFast.packedGroup 6 0xecc2b0859902d20ae40c841698b2a094c47f4139800e009c474823f047223ac478814311ca0ae42ca858f03d6239a039c077065a0c8a013c4d100c21654056810111c602140c485610b3204e4478802710fe050c47288db09b623fa013c0ad00c2040447180850312157400380c7006201cc47a8261004d01ce195832308ee0cb403941398b2a131447f40ad800e031c05a810111c606240118029014602a40bf817302fa23f447288f11392050c11f890110fe23a405688f502722112056c011002b117447f4007806200a40f388e9002a0dfc480816911ee0a4c47a80ad11ca1814476800706460cb40e588fe800f00a40118011002a032405688e515c60dfc480860511da0ea4065800711e2079c474810111c6021422f835a815b0dfc48084d10159117e14988f502d210be21788f6815b04044718173015910be23b882e815b079c47480610202238c04281890052008c00880150192032c056857d02d223dc07780310c590a4e1bf89010052008c00880150192032c0f388e90202238c0c4847f076610bc4728173052510be065814315c60ebe2cb884510fd05a61bf8901075e00a40118011002a032406581e711d20404471818901de05a42f9437f8052008c00880150192032c00388f103ce23a4082810302020624018873f09a611dc53c84d711ea23fc22f88f7085e0dfc1c3829d11f209d41d2833707a228cc0ea445f8052008c00880150192032c0f388e90202238c0c483ab052605cc472814315c6165c29b887e85270984416416980c202140b44195850e23ba00ac3c5002905a60bf80ad0afa24da00ac00711e20054477828702d100561d081e711d2018408088e3010a062405685610aba15f45008a1f032a240414983b711ea23e423f801507420c5c2e683350bd221fa149c10111c602140c483a103ce23a403080ad0afa0654480855d143e03bc47b893711fa0ef447a847f058e098418b419581de117a003c10111c603bc00382930afa065422fc3c107760a420cac2930afa001c1e2810111c6079c4748105020600bc22f847714f223d40ca848982fa062407780310a5212160ae83ab0907104c1c288f688bf1354003442f88420e12192c60911e90a4e00383c50202238c0be81e711d2018404281050206062405688f9074a0e8c47a88f714f220ba125c3a711f1001e1e289010526001c29688fc826b11ec47f4007864a00c453788f511de079c474847f00c204044718085031205f42ae8547143e04d4125800710fd0c961d983af0be10a4e23b89010202238c0be81e711d20624017820d11d6134429441e78b220414081802f03ca079c47a824f890a123428141e7820a040c01781e5049e240408088e303120c4c149860110fe0f14192817f11fa0ee447b88f903ce0b821e2c1cd11f10c96127860110fe24041d98477010a0c92149c105020600bc0f2824f12020a4c43f860311f10a4e0148023002203240658105020600bc0f2824f12020ecc23b810111c602140c48293064b04e429e42938052008c00880c902fe05cc47e88e515c62bac17041e791ea07940f3847708be239c43f85dd11fd0896018860c831308940c489010446186a148c8fd126e23da117c29102410626112821b01de00bc11783bf07820eec47c88f511fa23dc19281e504ea17ac0c488e10c920a464e987f2831300bc112821b064a07940828293052223c43ec8188864b08bc1df88f5077623dc16383c111fa23e411280ab01de00c400e8023005211dc47f8337062e169c2bc8269126e093c08488e2845f00a410d8023044a00c400e8269045e1354127c483091108be0188225043603bc00883e102120e1447188f709aa11dc24588f50ba210f447e4225843600bc4748225032b0834475419180fa23920c7c47b085d009601780110bb211dc01281db11d1009601281cd034600ac008822d031e021c04488eb11ee08c40d683b711ce019443f81d11416150c517418f845a0ea40e681a313f900960158025030605d40c088fd11ca23c41de89188313089c475418788ee122c2e688f48293079c4734123875208bc2ae40a7829223e40a185f511c900460b8819511d223e40e68011014e23f40cb81990326238447888e315b208ac13b8085078a2842053c8f9014e21fc0a1844311c9029e00888f9031223d4062834d068a1392008c8f9039a00441d388fd014e18f443f40a791f200441d188f7031223d405388fb06ae273a053c8f900220e9c47e818d088a2392008c8f9030e239400888f10332174a008c8f9039a048c0c388e5002219144704011832a23a447c81cd002205c41158a54802323e40e6819511d2021405388e3031e0644470801111e1061e47c81cd0246065447481710286061c0c5887f11c623c4042822b00e5073606c80dd049d048e23b818911ea23e4091887f028623940e683570be907360c488f5018a0ca2091c477031223d40b880c5039a048c1928ac1059623dc47980890c9507360ca88e90456073447886410c29048e23b862511f623fc09180010c7118960c488f502e20d4c479803f0b920224312464b807e1722003c071000e0c5a2dfc32f14e1062647c85bf11c206244728645832e174e22188fc8b7f23e42e988e501ba0e940ca88e900c205c432288f10322238c042864b0b7e157450f85eb063116fe0ca88e9043e) (q (ReplayFast.packedGroup 6 0x412081c0a710fe23fc0128595000e004409188f509160ef41db890111fa23dc0ef81db02560474081412388ee029c43f834f004a165418a89010776079a08ec18311c1009601288ec820b0ce42ea4025804a23fa07bc345023a03dc16285d5097a150c2d88374804b0414012801b002211ec23e890111ea08dc1284025814e21fc012806900d60f1447488f5067e23bc0f988e7034a00f403885430b4a282c0e880ab063100960f889010036029c43f8011031200944748493031e156406488eb078a08d4043868d11e21614505854300ee029c43f834906a223cc47d88b709a2251447e4025831207c4480801b0022292401288f511f207340fb8148804b0e8400383bd076e0c8418f88f911fa23dc09180370362078401241238112029c43f88f9069e13640e6805d0baa03dc2a5854d0a8e23cc2cf85bd095a110c1e8846111ca10fc1c3830911f60fbc127813311c2060c2e48123045223c415488ea8313062408241f7814e21fc19f803d07422b7a0c4c1f11202029c43f8011045a063c2ac88eb078a1a345058543031223d41d981f68313029c43f85710311063e11680a710fe0e841e281f7031e23d20fbc33f0a6d07c600d80a710fe004411b88f9019207341a783bf077623d40f3c8f7147e16bc2a68189814e0dc205cc03505960b4c47988f7068602e20b4c3a5065e28da0a1c24512020eec47b83c111fa17ac163808900c607341d081ab0366239c475821d0bc62d642ae410991da137c2ca83bf076e240447b8109035606cc473820911d504261db88f7077a23f41df89010b2a001c0f281070c52040e1a78102820f060c0c285f6820701740448223074217e42e48933006e0b2c0d840ad8c220ef4476832b059623cc01f82d311ee02b447d834d01ee040626f88fe815b22dc09c88f3105e00fc47b88ff0c2223b426f80f6814b1654516406591c2060419e4031802201a42a585990a86017400d80c91492090411f88ed120223c42ca8a8f056a094a011ca1911d1001e03288f5033a23e41e280ad11d2019447a800711c2062401188e502ea040a011c06511ea02b447485970052008c0528901006223f43c888ed028621fc2f3880a814b23e403288f5015a23a423f83c5000e23840c480a502ea23940a183ae815b00c447e8011015a24041e0843a815b23e4056887f00ca09f447a40ad80ca180c47a407387722192018c0ad11d200c42ca861a806301cc4718031055623ac043800711c2060c0c480ef142900c61e288f101de001c47081070306062450880310201041e05688e9000e23840c1806511ea062413a861111da23bc2ca81f103d2041c43f88e7007a01c42a681690b9216bc23b8908820f07c447f833f10fd02b61e28106806301cc4718031011202b447b4107800e23840c1806511ea0624081c5e7014902b61dd815f070902965488829063501ce00388e1010a019447a8189078a23e41d2889280cb001c470805f0206029403288e900e6238c0bd8189010a0f142ad857901de00c400e802300520044134824f07c2057405689d7087a0a42039c1070212093a032c1e710fe029423b8065000e2384018827703ee23c4051818302f623f447183bd055623ac3468a0b0a8601ca0fbc00711c2019413b88f10312029423b810303ee09d400882b683ef08d411d88ed11d6165429441e780ca001c470822503ce0294081800711c2050c472817511f2073423b88ef03f207dc47688e711fe225426280851202238c243848113c10896478827703cf1804474410380ca09d400388e111f20ea41d3890111fa040c4748277053a23c2052c031014a0caa0e5c03f039a03dc1e888f7070e2c820c8c2ab11d505a60c489b911d6021c2e440a5800e23840c480ef07420ef41db88fd11ee23e40c18089039a2852032c065077a23f400388e10742060c47c81cd01de06241db88f701122842032c03106460cb40b489d10a92079c43f80a511d20194476859500ed040e1d4810280cb01942688102814b079c43f816913a215242b98a01065a06240e5819111da029403241e782860d5c47285f511f106461968189032201c20e5c643032300140e74169800e23840b48183032223f200ac01512010646008843a82d3001c47080ef024105662368a0e80cb001c47080ef00ca08dc11982350462240447488f111d623fc23d8891140215cc53d4065800e23840c480ef004600a400880c900ca032c07588f910fe23940ba812114222744000854900e204e61a788fe820b18444744103844a2402080c52d120102b61de83b711fa105447b402784ee073a003c031004e24040818325000e009c480824111d208f447581a9031202b42f381d0815b001c0138901048223a4030810111c608dc4768595015a031c042818901de00c42c185850af212142ae4103800e009c480824111d208f447581a9046e23b42ca824311e2031c08088e3020a040c0c4847714f223d4244857f03a1009e003802711da08c411988eb11d204e42c1815908ee1a320acc1390b06001c01388ed046623a411888eb0352056400380c700620caa09cc10111c6001c01388ed046223ac11988e9035202b4063818901de00c45098579041605742598482804f04e447a802711d2001c063803103ba0caa09cc02711d204e443f805d0202238c003823f11e2165405680850312) (ReplayFast.packedGroup 6 0x28bc2a18a0b045623c405580b704ea0a2413f81d30c0e11dc2c5400b8002087c0f988ec800f000400280eb11da0884478821d11d6088c480821f11d202ac053887f000e0a2c2a14007800a03ac476800711ea000410f88e90bbe03a2003c001044223c410e88eb0446240410f88e9050a26fa001c0ed0009000600380010152004447080050196029c43f84d111f224041d3800311fa23a414e863a800f0004054801111c2001406580a710fe09d40038a0711d1001e47c8003833a23d4053887f074e0ea447e8901091602b2000c0030062150c2c6801111c205ec471800b000223a425a800d11da0aac47580e9034e081a001c00b000223a425a800d11da004447080050196029c43f805d13f200dc001803f007a284447988e704ea009a000c0a710fe001c47381a5000a032c00580010a86282c0e7858d001e23b410388eb03a2004447084b505561e6c0bd88e28003001406580a710fe01bc01880010029001e00788ed001600444708005014e21fc25a801502f6060c0ba88e311fa239457180310a86153450585bd000e23d42908901053a09d44fd8190800f001400888e102ea2394571818311fa05ec47180b7016202bc053887f000e008c03288f30202072a032c05b059600d40d181d108ee2972011c005002223840ba88e515c6060c47e80a710fe0d141a6802311e500c6002801111c205d44728ae3030623f406580a710fe1e5c03b88f30b2e0d3447a8023916e23ea00ac00f11da004447080a70dfa21fa007c00b096a003600888e1000a03ac472817511f2032c05b80a710fe01742e389f90a8600fc03b801511e60ce431b400b8022238400280cb014e21fc47881810046186c00280cb014e21fc00888e111e206040118031002223844788181014e21fc02e80050196002c2e38543001a23cc0078037007a239c013c1ab000a02d405880af014e21fc00381e508ee00d43aa82cb11ee23d450d88fe801f004447088f10302029c43f805d000a032c00589f8801b029c43f803f001d002e478801111c20004006800b11ce003c2a18a0b004e0b24474400f800a032c053806f10fd002e12280a7037607ec00288f1006201944728ae3010e23ac4dc80a710fe003c005801111c2060400280cb145e01a42a1854b0b4a16640c3890105621e72032c0a710fe002c00888e1000a032c4658a2e8063004447088f10302001406580b1014e21fc0038275006223a403280870112002c47588f70366019c479880d11ce01a60908a05145d019e032800b000209d400888e10302001406580a710fe23e41a28af700e1019600888e10302001406580a710fe01742e3854311f2019436e88f280cb00444708181014e21fc00280cb016202bc00388ef05020a3403288e7007a04e42e4406583560b3a018c01111c223c40c080050196029c50c887e802b0d3403b4011800e004409585ef002a23d42f3803111da087c053887f002a23d400380110256019c00280cb04c214da018c007002204ac018819511e100c600a88f5000e0044095806704ea00c447485e7000a032c053887f045603ac472817711f20ce40ac4031800e00442c8812a802b01e447c88fb000e0044095806704ea001406580b7014e21fc1a6801511da03ac472815503da0a1c147828311d223c4363822b02ee11dc0ac402588061fb200ac0a7000a091403e80ec800b01a447a80a5000a0ef4257400580d223d4053887f014a0014470818111e20194008817b11c60234035818311fa272400a400591f2019403488f500d6009401888e9043e029c43f8007002204ac13a80b90a86282c4fd81cf03aa23ac0028477011e20bc52e80c911ee23cc11e80f7120102e647c806911ea029c43f80250b2a1b7403b88f3065a2982052c8f900ca01a447a8025006223a410f80a710fe165405288f3007e0d142e4846d011210ba052c0bb11d6023c032806911ea01ac012803111d2087c053887f0b2a017400882cb014a157404488f7076e032411e8901017211dc2368103865a273a05cc03111d204d433140a580d223d40528323014a01a447a83b711ee02241938477017102ee47c806500d223d4012803111d2087c053887f0b2a017404381a90a522bd42ae84770b26151c36e88f3059602945608b2911ee2404259820a814b029c43f8025065a029205cc065004a00c4474821f014e21fc2ca805d0999019647c824b11fa009401888e9043e1654053887f01720194478806911ea01ac1d483a3120223dc04889c88173001c0088067025501a647c8025006223a410f80a710fe165419c83a50bce14da018c025048a029c43f81030482240447c803105c223d2018c0690206009447c823911d6086c2ca80a710fe23fc1a7810503ba239c560803080d3040c1208901004a23e426e83a9047223ac043823f11e2086c05d80690b2a029c43f800700220cb408288e7035616b447a88ff017223f4056847703c604ac470818103ad02e6053887f00ba001c0c286130b8e00dc2db80b8820b00f410781a7148601c2018c1ab004a029c43f8103047223ac12089010436031c05d8069000e23dc2598031150a23cc02d8035059623d419f847903ba209a081c8f900d2009412280a710fe004447f801b069e0324081810911ea0c54480814307820eec0f288fd11ee09d408385ed045e1fcc00185af0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x46408e812282531c5c0e087ee823b0bdc376839f0b020d7408e89d68247048c094850b0a3e05640e941d980fe143a0e9c0770ead0566091812902320f7403f850f004904a608c800b0e121ef43e087450382114c55283ff07d211aa091c12305ba100c1f34123824604641cf85810dde0d8a091c00b024604a434986ad0d621dcc34241298246002c09482dd15fa1e2c572874a82530464005839f0b020d8c1ff8aa30e8d048e00581230e1e1bdc342846516d9048e00581230d26070435641238016048c20181268247002c2328afd0e95046609181190ecd048e08c881d03a6097409181590251074e00581190f59062612e81598a220f4c39a41298232048c094800b0f5e209c39186c504ba05640e9880f03b20ffc137810d1572208c0c4836f05ba2de20ecc1190252002c1ee87ae83a7002c094811903b2056208cc4070246074c09483dd023107660ec812282330bd4251800b00361abc3ed8711060e0afc01a811903b21edc1e3809515960e4416e836f156e1f3a0e9c1290952128c43141598f5e079c41241298bca048c09484eb128e06ec58782dd02b2002c3d887070c2e18643cf86a50e821eac2838acb16f22dec05380df06da0da425982050a6209cc43882b50262044429d415981a21d9a094c5e5154a056409487e10562074a094c5e5025201de4f282b100ed04a638a87790251074e0fb86c282b3002c4db41538e0622fc19f898c82a31e9c4f386ac829f044c13d8af0824f0fb4089874680f70bcc237401d837611d2005c01d001617ec03d40b580fe102c1b1401d956a02d400e849f10910076255801d001620442aa851703be2cbc1df883d0036176c51240b5803a1af2032c183083d007603d800b0036008c093829f00fe00740a981590169007603d800b0036008c00e82bf00ca2c3c28b81df165e0d4c0f0410b85fa102c0c440b5816a139a03dc00b057e006c14f812305ea0c1c0d5810703a600d4093810b153a053c0a8807b13bd048e28c8696816b02d4593812309a9062617a801b08de13fc22d818883bb0c04563885282b30a6412b815883b3006c0d0c2f506022324237845b020d04d605b8123818a0682050c0a1009a0d8a070c82f05c9002e09181d901c2002c36c819f0c8e109c09a848e83b303843fb412381c2048c379850882470384091886281c3002c09181f909362a943fc83ff00fe100c42486db033e0a7c32382c1084e10a4122885d03fe080456180e1153e07640ee41f98246126c254881a829b10ec0c9842482531bc43ae41238252048c3fb84a90fbd048e0058123055e0a7c28b81df00fe07f45528507004a05b43fa83d903f504a60058123055e04a4552840713ce1b02094c123055e0a7c03f814c82470a7c0ef85170036289443d829502460efc09484cf0192078c03d83d4829b27ac1ea40e983320322005c1f909361294005886a81670f0411b80c8801707e425284a9103e082428b801b03be0c7414f807f040e0f540fe800b13820964059820b0816053455383f101d1082e0fc84a5109a2bf43c6420983f2129436f41e180fe0a7c00d820703fa078401a82d706bd002e28b8235046e002a103c267053507e60fc886683f71ca452241f9853e07e424f886283f31cac15787f712621cba0fbc9e70fc107c616e83cb159507b6214881683cf1dac3bc87228273067c22684df058102d605a89c28033006409c418f8032063a0c3c019030d060e00c8182831300640c440e9803203a2083c019020d029600c80a483c7006435b406580320192008c019002100be00c802e83c3006416741dd80322032002c0190009076e00c8aa083af00643c840238032008a0eac0190ea9074e00c86fe83a3006413441cf80322c4a0e6c0190ab1072e00c8918836700644e441b18032272a064c019019100d600c8034835700641ed4069838201a20d4c2c305d106761e685868147028c0384153953a054a0cac4090a49064629284f908e5058e27c8aaa800300040b281631255000600081611219063e0468ace8313041c1fc41878a06060e1f083df006905660c581a082ab02dc059843a829301c401c803b0001050e06f83430b3504e604788c4826b026c54f412b875217e2037c03b01aa01ba072c4e90736039402a412389fa14042484055873601541cc412184ce157a08ec40b1589046e4ed80bc821308ac1138962820f046408d8034820b05cc3b84101874a16fa01cc039108503de0b0866c81db09941c140e381c62a2a074c05713d1032e0bd8832817715bc2c285d714f5025e1088096817310744e6402789f2140401340b18a26251c0f48b2e815f103c45340ad85de0fd2055c51308ae251c2d4851a8153130427040a7812a0862052c41b09d101f611f81e480f327b4552807788820af2035c3a507a1011602282e90aae0262034c86108d1002e005849080cf0e942e740658a02099c13282f108dd00be017803309da1bec187404388ca01d459d82ec806f022425c403180a2027a013c2d7064d008e3c982bf15420bc434a4015873e0e6c1668384802302441dc8ae8801f0bdc1fe400d8ad2045a005c50109f20a5a003c3a7030a171a002c24315d9000e0b38042800300044748611014e001c001400191de000411588f1045a240447c800711ca001414e85d2800b000447f80a710fe0014065800b11ce) (ReplayFast.packedGroup 6 0xfc36e838f03d32cd42a241e7867625d20f0c1090c5d076e0e581fe83b308dc1dd8a568117034c045809883af0d0c4ba41d3826624fa0e1c3a9074e25dc0eb8972808b0e3c02241bd888625ba0cec41306e506561b189ce831325c4222896e82c711144a840eb8752058a073c15512de25cc221895101ce03ac0ff4187866e25d20b7c137127d05b6138816e82d710741be4087810e29d20b1c4d907a105763ef815d103605ac0ae86a30a620ac40b187ac82d7130c40e416380160a84410415d9142001c41041598672052209cc2a50271054e0e882ac80d70cbc03540818ad616941d880810b9500064408001067218aa000c00112960004483892482a310a436b41238942048a0a7c2bf060a00f401a402d805a1c12013c0270df211ba09cc40d1389037e20682a281af037c06b88be80eb151403a412b88a21baa05dc277017504a615280f8824f058c0ca40bb845602ea01bc349006d048e26083c8823f0234048842280cb0754032411983b6061a085c733012a20e205bc4090545007e00f809c80a30e7c028809d073202dc5a4400b801627d2063c0c703c9041e57384e281f3103429540e18e0203e206ac40f0a5500b6016834f11be233a036c20100da07f2067c60b0aea07fa05ac0b5116102fe05f847b08fa265205fc96b08f225da05ac96b015b0ce44b740a189162b9a04bc1531182267419c899280f7078c2744079882225c203bc2df033901b611981e48057033404b400f8056003a033c0d500cd010e11a89c0807b116403d4037807a010a017c063006d0076111812a802f05f4036400f803e00ba003c9f50232005c2fd800f000e12943c3400f802e04642fd800b0232005c00384a5001e001c25286d9003a046400384a507fe2a9c39781f1106900760508006802f001c24f800b002e00743a6850b02b2147a00ec007002e129408c800b003a2d1c03b401d954a001c00e811880ef2d343be4017800e129424f81190a3201e403b80170a16147c1ff883105f22a9a03bc07902322d1c03b4079800e046400b83dd003b100c1ff86cb0d9e20ac0f88aa6802f001c03b849f01c1001e08c801700f20bf400e8007015a046200ec01700f20464003800b003902b6196876f154d005e003878d002e001c0564017823201dc00b82f7016a046200bc077019e041c1ee83ff04ba142c1b580d1038606fc23184f7021a03d455c825d0a1611dc003886f106e199c42f836f07ae2a4c4ff8017045202fa083c00700161f2a067c00710cd003e00787c6803b0bf400e87ca80f3001c0058079019e1d4203cc007001601e44de83dc803b097400e826c81c3002c3dc86a90806049c0a782dd03760a9c3e440cf95f21e0a03cc0790f85003e1ee83ff019e003a056c86b0936219a050c4a50016147c28587a702721ab203ccafd0d6501de0038aa5137a1294379405585fa11d2012c40b07ee102c0568106804705b43e240078232008c0858119000e008c0128aa500aa01dc005849b02d6048c0c4875c80ef04640038023004a2a9402a8077100a046400380250ebe057435f4055800e002c02a849b02461ab438787b502a2188c310874b0f4e2e14396819f03720ad443883ad126e0b042be86a080ab198c3ea874d0f521edc3ed87110c4e1abc03c8871012a0704053819f056a0acc10b816f15ca0924323820502220b7c2168586804b0bdc07086ec804704640038aa500aa047c094801b0046002c050802502d70ac45a784c308f61a443c540a18142100c3e087b300f21cb42a0842716be1eea094c00b025201fc0ac850f08061fc208fcaa50016001c08c811f0936048c396840308821ef458587ee80ab001c02a4123824618fc403411f8a3220c4094807f02b214643bc850f023d015627484e30d16095c1dd805482b3100c3bf412988061efa091c15100ee201a050cab50f41001e005811901422d1c58782dd128e06ec196847709ae118425685c10b8616cc091878b000e142c3ee851f0806074a003c7430d2617fc2fe86f7012a141c1ca8b79014e2dec06f836f06da0ddc10e88a3000e14c2091c0a1128e06ec005812301a21aa2091c119065a11dc26b80a108c212b42cf894703762c3c16e8b470fba03440dd800b14fe1c243d9861d02461e8409480a716f60f0c1e682b515e9048e3848acb0f65028605081230a16147c03b87588247002c3a340a181421b6405081230ef21a22091c0a100161aa2050c1590142048c12e847709ae0464196815d095a170c1ee826f07fe0434087811104da2ae40b581a5037a1a44158871c82d709742858279023201fc28788070c6a1f9c400853906de10a41eb841682bb1de4392877904ba04641ee826f07fe04341368ab908ca076438f871b06de131c20c4159824611dc26b8119065a002c0ac84ad0f6a1c3c3eb86230c421e9c2e185c50a0e21c404a8579033e0b0415e816b048e092415a815d0862158a0acc00b0e1602840e089bb04e609b41ff810d09e611ac16e83fc81432ad4050800b0e8a074c55240a1956a002c05086a70da21de4343412993ce1e82050cab50232002c05087bd00fe143c3f740a1956a048c23b81190016028406881d902510286438832d0e121ecc3d087c10c3e18740e08095157e08644dd824704922b941018205048a0ffc17382df01422b5c05f807f110e22340f482128247)) (q (ReplayFast.packedGroup 6 0x25a4196832f139e25aa008c00912d2005c04880e712de00ac45886dd0a8615dc018801112d60edc16980390192063c0b8862d129d00e6048801712de00ac008896b076e04cc49f800912d222c436e8547018625bc45880d900ba039c0ed8967030207fc0e181cd0262258a008c01703a60e9400b8031001225a401588b10dba150c2b5854701b2017407385cb12e615b4008894f043602140bd855c8063009449680f103a500ae0a280168013005c012892d006224440ad896b12de0024069816702ca25444a78145116202d40a48543026624fc040802a8063039c1cb8a8a802f0674012892d002e24444b88031070e0e5c4b78969007222c436e85450a7e0cc40ca896a807300c400b891112e20e5c4b4896f068201fc0ae40318062008434e4031802e2444073809e802f0094496801700262542015c07312e5005e4b88025125a25bc0048165129e01cc0d4401382ce0022006c3bd05a60e12004c02b03fe00ac458896f019a00ac45880130106016c012892d002e03cc4a7808d01e224fc00480ef001a25bc069804101ce00c401c83870716151c4b682cd03aa05ac0d6897312c60e9c221895103b2010c4bb8967030a021a041c1fd00570094496801701e224fc4b7813712e204bc0b14017802625bc012892d0082005c4b8802b059a020c04588b1006200e41c385450ace045c1f1809303fa016c1b0830a81270094496804112de005c4b8802b0106022c45883930061022e009802b039e25bc009801712e200ac0458387103206a2045c96f12d60e9400b89710056020c0698025125a010407380990116154c50f8445087e25444b98319002225d426f80bf046e2592041c335020625aa015c01712e225bc0698025125a01044b6838b0132154c2b4811701da004c012892d008225bc4b8896d071600ac458843f12e6215c4b582cb06aa1cf44e28a7680570d34018401792de034c012892d0082005c458802b12da285c56e402b802e22c41ff801312de034c012892d0082024c0ad896b016a05642a185450aee159c08b802b02b625ac1ff817d089100ae4b78025125a004c16e844312e615b444180f7129d005e009896f004a24b41ac814512a204dc49f802b12d60e94041896d012225bc069844312e60ee42b6894f002e03a61e3815c802f017c012892d0082039c04c8497002e086c07489668107034c020838b0132154c2b787988057004c0a2895112de22dc0f3401392de25a40eb896f12d21d842a9856911ba22c4012892d0082004c4b8802b022a020c4b5835702b9020e3b085530b42287c2a7838f0106018c0bf82c302d20bac29a8045837e1262015c025125a03c40b740138ec2154c2b480d307ca297c0098044801b25bc0698025125a010409e8971005625a41a083e50ec201142a98013001900ae09e897109ae25bc012892d008200ac4b6838b074603b4045402b827a25c44b781a9027a25c44b7802b02c5073e1aa89ce8057073c08182cb01ce004401588b106aa1e04560402b812200944968041007200c41c3843702d6104c015894e839f04f44b884d712de0094496804112d60cd41d2808b070e0e2c4b682cd0d3a06764b781a912e105fe1d2819c827b04f44b780d3004a24b4020817f12d60d5c4e7896d071602642a785b1039e051445b895103cf110c4b941cf86ae273c4b6896f12d20dcc209843312e6110c0e5c14512a105fe26b896f004a24b402083a502fe25a40cec38f065e022a0bfc96f074a135c012892d008205fc4b6838b030e022a0bfc13d028a25441ac804f12de061c166896f074a135c012892d0082022c221838712e61a7c186413d92de00944968041116223744b4813d007200c42a18387071615dc4b6809102b625ac0be89730ada168c4a7841301ee00ac4a8417d888602040e9895082b70d4c4e7413d92de0334458402b804a24b40b280f30a8615142bb855102b60094496816501ce05fc0be897312ce0ee40e781cb005504ee0f3897081c303b40ae40cd869e25d2015c96300562592018c039019a28a2012c03112e20384012896f088a254409d836081c325bc0188971088a2544070840512e503864b78031087e25c2018c96f004a04f409f812d12a222c449f803112d60d4c4b486dd0a8616c4221897301fa03844a740fd877a15b40c9896d033a10d2070c6dd0a8615ac0654031827a2544096893f027e00c44584079945a22c2012c079004a25a44b781e902b901e64b8802512d225bc02cc34102b9009602c8971004a25ac4b78067866a057202cc13f116204f44a8812d127e00944b5803180ce25ba012c059004a0b4405e86f908ae03f4289868f00f10096070896b03e20b2c4b7803112e2009421f8a6712e507c64b7803112e203844b58ac3007d03b61a5897481c300c44b8896f066a0574012c03113c600c45538975065a00c44b780e705ee0fc41778a8b06aa244445880d3007215342de8025105e18244b68977071603aa012c01b004a25c418f80ed01c206a621f897281c31624070403f888a10fc4a889d912e500c6205803f070e00c201fc96f07e625a40f483e3027e22c401f86dd0a8a14fc0d482e912d60b144e7896c83d30d1409f88b080630fcc4b4896f07c600c44b5813f139e22c44b68345007e1b741c482c503d100c61f9896912de0f8c073832f058604fc01888b11222) (ReplayFast.packedGroup 6 0x6c2004c0c5002e1a2a000c0af09d2006c0f9852709f211bc00081c7057e00c2000c4e9113e13e423881f509d20a84000802704aa050400b82bf04ae04a4152889f029601b427c805708de027408d82a100020bfc00a4001857e13a40118129054a227c27e84f9001a11c40fa80010296282406782ac8003227c27c84e908e207d400680230542005c08380010012095c28c846109ae04b4566809d0c56054401689b1119e12c448d4023802e04d43454001857e13a412a82a1002e07940048001028e02bc0114027831612da011c4e903e6149c0fa8009004e0572004cabb03e614aa000c40d09d20a8400080af04aa0504152889f09f21414238846f037607d40a5811b00120a84157853301a2008a000c2a50a4e13f407c80290002053c046808f0559000627482570a4e13e4006809f057e0a84189846f08e207d407c80af04aa005c0f2811b02962b343f5800100a607b401f800480030c4c0008151005900a6295840f005213a429384f908e207d423784fb13b601740f1806306f2107a031c4e904aa149c27c847103ea017427182570d9a13a429384f9001a095c04e839a80bb04940cd80fb029500c65af803080972d3c4f283b50562097415d82bd01a2277406d81790095016e02d86db0f120a8409487c915e6212202dc00710d9014e3d786c50ed62bcc40a404f8fa603443ca403d82ae096c1564021807a0082026c03d14c500de01e8036803b00f400e404b807a2252024c03d11a1011601e85c6808700f42ae404196e6200a01fc9a708fa2642008cb45002100f63188a970bc100ce19383290066031a01dc49d02b900861588a23057a093401040278a26148c0138096802300445b34039873a068201bc3c300ed00c608f8064805708545a04025822629fc1f581bb05ba11d2010c25d169e279406889dd076a05e444a401f8382113a00dc47109f2227a00bc5130a4e296c58780b106a60b2c055401382161b82008c00909e100363b184708013004c07282d9001a004400480b906f2006c00b8a4500a6016c1cf401b835a28e2009c09b01c90046008811f16be053a008c00d038a28e40e38011092a060a008c03d001a071c3c281d1029e057c008400d801a11c418284ff0a0213e422d8a390f0a04640af8b5f00231094156837900250036072800d06f2026c20e8011002f026c04884fd055a004e0cc807a8023003404d841d06f60de4048836508ce029403d8199032e0ab40a9850104d613a400982fb060602f402780108027138c25d825b000e0e7c16d8ab7113e004c4ff886880271bd43c58a8310b10046307851a801b039404d82d9084e28e427184bb0d6a06d2004c03300420722002c0e7001225b4008896912de00141c3838b15162442002c0131162007c1968025125a00ec4b780d900e215342de800912da0e8c4ba800512e200344a883d1087e25cc0c680168023007c1968025125a004c458803b00ea0094496800512e20f9400988b1001225b4162801f00760cb44ba803712b6039c29f82e9070e0e345ba8910800b007c1968025125a004c458803b002200344a8800912da0224073835312de25d44b480d90dba0e2400d82c5167a150c2a684650b6216f44ad8373028603ac209896512ee1a644ec83bf000a25cc4b3842b03c1007e4b78975002622c400cc34f02b9004e008896f002625c400c835501c10066009897112de0044004896d004a24b44b4804906820f942da8413007d004e00681ca802300344a88011025e25ac45880ad004a24b401d800912da216c4b540118026004449f800912da25ac00c87f3001a25440a2813a8033009449680f1001225b416383ab01ce169c2d585b313a20dd42e580cb10aa25cc4a78967011a06cc1558b08802724fc4b5800912da009449688b1007602d400987f2802300444b740138b5616bc4e8854d01461d4a008c387001225b4006895107160e2448880e312d100360de818912e600344b58011030e25ba008c97302ba004c196800912da00344b582c70756018c012892d01ce0d644b788b112ea037401d8071003601e42a1857b0b4a0c5c05f81b312ce05dc09889630032064c0084013801a25a4004896d12de0e2406e832d12d625d41ae8013129e064c00b806b0b7616e450f85b302d20dcc05f84131441005e00d80e709be13644b280b312ed004e00d800912da25bc1c480dd004a24b402482c70756018c04480e701e6058400b814301d6004c4b2897712b608dc0d9804b12ce16744ac853512c6068c10640178b76287c3f94013801225b40a181f512c90036012892d116e25a44b7800d06ae22c436e85430aee16c407e80119252253a006c3bd06460b54004814d08650026012892d002225440048013122100264b7801112a2079c004896b0022254400b8025125a273c28a832d06ae253c458810508260032004c01112a200ac4b78387004a24b400489690082253c04280f302e60584021803100720244073821b019206644b38109003e0832021c32f074a0b0c03180dd0092171c2ae8a3d0b0e15942ce8a1f022a0bac0228168808300e40188193087100e64b7801112a20ee40f3402b806225bc0088951002e0094496802b007225ac21b89cf1642104c1ab894f020a22c201cc039009a22c201cc96f001225a436e85430b4a0402018c01112a2079c4b7402b8012))) (q (q (ReplayFast.packedGroup 5 0x2c14003400980322632003c015004a00340038027003600dc009802305ba007c5a04007804a003400380e9004d001e00d80210052001c555805508b6116437180088053023402f4025801a0094003801b085200a40138023005a067c595810d08960ffc55980e8801b00d4003c01500720acc15a800700a2014c0158027004a008c01481c110e20034053826d05ce092427a825f08520d9c20b4053802a008c014801b00a210a408e8007004a01a40cf8b2b009e112a028c01b0052008400383fb004900e600a89e7004500de0098394806b00e400d4009806a00dc0044011802202a200dc015003600940148023022600b201ec03d00a2015c45f403d80a62302004c03d0d3a002202fc0910079014e029899c80bb0cbc0ae4057866e0572029c33902b9014619f815c809f0d2c0ae404d86760572025c33302b901261a4815c80830f3c0ae403f868e0572004c421001100f62128008806f057c004403180be0132016c19f02d9001e00388688027001c009402b800e19aa014c0070f1d009e0038838804b001c3994023800e1b82010c3d90011007e0868ab70011007620f8008802b1c6400e801505421e8a00ac0150fee1de43ac40158d721d6400a805b003e1c6200ac01d05421e8c5798014803f007c3f280950ff6007400087fd0eb212fc0918455036e057410182af024e1fb4541803d1535007e3ac801d00021ff4319814f0d7200943f68127060207740d788c902ba0ffc02880ff084e111a00ec0070ffd005609c87ec802312840ae400d83820c42005c2e302b900263fa80090d36067c006801c80131fd400580090002004415080150f99004600482a10fea004400b86aa802300243fa80110226007a00bc0170095007e4f381290f7500463fa836b033e2d04138870c801b0a84004c009000e200a004c00b001a001c374819f0ce61e5439b82bd008200240868113057e214417a8011060e20ec20081ab006a06e40ab8120801b001c374887713ce0abc33887950e6e070402782630a3a21b43a786c9001900460088301073100765858748802b123c4f2400b802a002c5b887f48017005400587a50fa20e04386401580161aac34d86bb002a1b9a005c6d70016217c00e82a10e6d007600e83810eb50076010801d003d00861c08802803f037c1c088010fda044c53f8b6d13aa06ec16e83ff0321007603486d5003e129c3f68803016e057200dc007109d005e286845101822d3c1b582b10e760af451180f509961324024401593520082006c19f0382279c225827304da0ad41598111021e13cc277825f058211ac297803700390026015827280030004004876d02aa) (ReplayFast.packedGroup 4 0x29ac1df82ff0e71001e00f801b00b2019c4c1832905fe019c4c183bf077a1da2000c001000d00862938006803f0a8c003401b938a001a00cc40f000d003e206800680130a94003400581aa001a001c00701aa001c1508007114200640048137128205144a98175133a000c4bd801f003600140078329132e26341d588c68007000c0fa8009917e26740048049130a003437c401f874225ec00f82ff12fd007e00f801b000a087c03080190042011402185430176250409b812d026622fc49a806f12a5008600c818102ee25040998952803f006406b80db028a254a00dc00303d622fc00d81df133a002402480a1130a267c5308a6905fe266c296897e8037001c15081eb00660022001c00700322c14150801b026e04fc0a28941126a254c0ba80f1003e000c0f7897a803f001c00c801b026e250409f893501e22584023814512a605d45828005034a003c4cb801f000e00144ce8b0515ce267c23d805a8037006c0fe401f931a0b1c018400f939e26344ce847d00b5000e00380db12c2011c4ce8019081a26e40198979131a069c10e804b005e26144cb800f157a01f448b800312fd006e00388bf0542002445080328033001c4e2801913321be44c2803f133900664cc898d009a267200bc0170fd9004e1508006801300f40048992801b)) (q (ReplayFast.packedGroup 2 0x340038019002e002c00d805b00762c5c3c5401b802e001c00c800f0016003402d803b162e04ac39840178f8e008427d89e5084e10a404d801c801f003c3dc8847002e1dea007c00f000f000c002801b000e1be400f804f00ce264a00fc01b000e1be44c780571345001e00f801b000e261c02e898f0652) (q (ReplayFast.packedGroup 1 0x54006805b0006000400287cb169e130c4374005800a01040084003800e003400c800f002e002c43380410005002e02d800b00762c3200bc015001e) (ReplayFast.packedGroup 0 0x90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17664 : (runProg 6 (evenMask 217) (s17664,get4 s17664 0) p17664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u29 := (R u93 Z1447 93)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s17664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5626 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R u84 Z1022 84) u116 116),(R u48 Z2253 48),(R Z4256 u90 90)⟩,⟨⟨Z194,Z6715,Z194,Z194⟩,Z1369,Z2651,(R Z4712 u117 117)⟩,⟨⟨(R u65 Z424 65),Z6900,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1755,(R u121 Z2962 121),(R (R Z5203 u86 86) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z7737 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1921 u117 117),Z3498,(R (R Z5378 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5678 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),(R (R Z2344 u110 110) u125 125),Z4345⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6762 u116 116),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u84 Z1429 84),Z2672,(R (R (R Z4948 u78 78) u90 90) u117 117)⟩,⟨⟨(R Z514 u12 12),Z7061,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1803,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5245 u86 86) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z7763 u28 28),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1977,Z3635,(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5741,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1174 71),(R u48 Z2461 48),Z4476⟩,⟨⟨(R u71 Z329 71),(R (R Z6846 u28 28) u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u63 Z2830 63),(R (R (R Z4993 u43 43) u78 78) u107 107)⟩,⟨⟨(R u76 Z588 76),(R (R Z7252 u28 28) u104 104),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1829,Z3326,(R Z5315 u90 90)⟩,⟨Z882,(R u71 Z2023 71),Z3793,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5794 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1245 57),Z2560,(R (R Z4600 u43 43) u107 107)⟩,⟨⟨(R u71 Z361 71),Z6884,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1724,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z5027 u43 43) u78 78) u107 107)⟩,⟨⟨Z653,(R (R Z7526 u28 28) u104 104),Z653,Z653⟩,(R (R Z1869 u104 104) u116 116),Z3388,(R (R (R Z5348 u90 90) u96 96) u117 117)⟩,⟨Z958,(R u121 Z2128 121),(R (R (R Z4087 u43 43) u78 78) u107 107),(R Z5592 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5641 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1046,Z2282,(R (R (R Z4280 u43 43) u90 90) u107 107)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1374,Z2657,(R (R (R (R Z4928 u43 43) u78 78) u86 86) u107 107)⟩,⟨⟨(R u65 Z431 65),Z6939,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1759,(R u57 Z3020 57),(R Z5212 u86 86)⟩,⟨⟨(R u71 Z736 71),(R Z7745 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1925,Z3505,(R (R (R Z5385 u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5703 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1145 7),(R u63 (R u48 Z2404 48) 63),Z4352⟩,⟨⟨(R u7 Z315 7),(R Z6791 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1484 93),Z2680,(R (R (R Z4957 u43 43) u78 78) u107 107)⟩,⟨⟨(R u76 Z525 76),Z7076,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1816 u107 107),(R (R Z3121 u116 116) u122 122),(R Z5271 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z7823 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),Z3645,(R Z5438 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5756 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z4498 u117 117)⟩,⟨⟨(R u71 Z333 71),(R Z6861 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1680 u161 161),(R u63 Z2842 63),(R Z5006 u78 78)⟩,⟨⟨(R u76 Z592 76),Z7301,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1834,Z3355,(R Z5319 u90 90)⟩,⟨(R (R Z915 u86 86) u90 90),Z2042,Z3823,(R (R Z5476 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5805 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u93 Z1279 93) 121),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4612 u43 43) u107 107)⟩,⟨⟨(R u71 Z366 71),Z6888,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1734,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z5034 u78 78)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z7589 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1874,Z3415,(R Z5357 u90 90)⟩,⟨(R u84 Z998 84),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4112 u78 78),(R (R Z5604 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5663 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1079,(R (R Z2289 u107 107) u112 112),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6729 u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1384,(R Z2661 u116 116),(R (R Z4935 u78 78) u86 86)⟩,⟨⟨Z457,(R Z6961 u28 28),Z457,Z457⟩,Z1764,(R u57 Z3033 57),(R Z5217 u86 86)⟩,⟨⟨(R u71 Z745 71),(R Z7751 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3521,(R Z5392 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5713 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1158 71),(R u63 Z2415 63),(R (R (R Z4435 u43 43) u96 96) u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6808 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u63 Z1560 63),(R Z2692 u20 20),(R (R Z4962 u78 78) u117 117)⟩,⟨⟨(R u76 Z578 76),Z7122,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1820,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R (R Z5281 u43 43) u86 86) u107 107) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z7830 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1995 7),Z3661,(R Z5450 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5766,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1205 u20 20),(R u57 Z2509 57),(R Z4540 u117 117)⟩,⟨⟨(R u7 Z337 7),(R Z6867 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1695 65),(R Z2874 u117 117),(R Z5015 u78 78)⟩,⟨⟨(R u76 Z596 76),(R Z7413 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1838,Z3373,(R Z5324 u90 90)⟩,⟨(R Z940 u20 20),Z2053,Z3866,Z5485⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2608 u116 116) u118 118) u122 122),Z4641⟩,⟨⟨(R u1 Z389 1),Z6892,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1741,(R u57 Z2945 57),(R (R Z5047 u78 78) u117 117)⟩,⟨⟨Z705,(R Z7593 u28 28),Z705,Z705⟩,Z1888,Z3427,(R Z5363 u90 90)⟩,⟨(R u84 Z1004 84),Z2171,(R Z4216 u86 86),(R Z5612 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5674 u43 43) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2319 u46 46) u61 61) u173 173),Z4323⟩,⟨⟨Z269,(R Z6743 u104 104),Z269,Z269⟩,Z1390,Z2667,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨(R u76 Z470 76),(R Z7017 u104 104),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1790 u43 43),Z3071,(R (R (R (R Z5238 u43 43) u86 86) u96 96) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z7759 u28 28) u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3550,(R (R Z5404 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5723 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1167 71),(R (R Z2451 u112 112) u127 127),(R Z4452 u96 96)⟩,⟨⟨(R u71 Z324 71),Z6817,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1614,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R (R Z4982 u43 43) u78 78) u96 96) u107 107)⟩,⟨⟨(R u76 Z582 76),(R Z7156 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1825,Z3319,(R Z5298 u86 86)⟩,⟨Z859,(R u71 Z2018 71),Z3690,(R (R Z5464 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5784 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1232 u86 86) u96 96),(R u121 Z2541 121),Z4572⟩,⟨⟨(R u7 Z341 7),(R Z6875 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1703 65),Z2884,(R (R (R Z5023 u43 43) u78 78) u107 107)⟩,⟨⟨(R Z620 u29 29),(R (R Z7481 u104 104) u116 116),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1859,Z3382,(R (R (R (R Z5343 u43 43) u90 90) u96 96) u107 107)⟩,⟨(R u84 Z945 84),(R u121 Z2115 121),(R (R Z4060 u78 78) u90 90),Z5497⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5855,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1363 u28 28) u155 155),Z2619,Z4688⟩,⟨⟨(R u65 Z415 65),(R Z6896 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1750,(R u121 Z2955 121),(R (R (R Z5195 u86 86) u90 90) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z7647 u28 28) u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1899,Z3443,(R (R Z5369 u90 90) u117 117)⟩,⟨(R u84 Z1013 84),(R Z2186 u122 122),(R Z4244 u86 86),(R (R (R Z5620 u43 43) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5630 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1023,(R u48 Z2254 48),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z6716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1370,Z2652,(R Z4716 u117 117)⟩,⟨⟨(R u65 Z427 65),Z6925,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1756,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5204 u86 86) u90 90) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z7741 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1922 u117 117),Z3500,(R Z5379 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5682,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1139 7),(R (R Z2345 u110 110) u125 125),Z4347⟩,⟨⟨(R u7 Z304 7),Z6764,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u76 Z1430 76),Z2674,(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z7062,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R Z1813 u107 107),Z3107,(R Z5253 u86 86)⟩,⟨⟨Z811,(R (R Z7764 u28 28) u116 116),Z811,Z811⟩,(R u7 Z1981 7),Z3641,(R (R (R Z5434 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5745,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1175 71),(R u48 Z2463 48),(R (R Z4478 u43 43) u107 107)⟩,⟨⟨(R u71 Z330 71),Z6855,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1663 1),(R u63 Z2836 63),(R Z4996 u78 78)⟩,⟨⟨(R u76 Z589 76),(R Z7273 u104 104),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1830,Z3351,(R Z5316 u90 90)⟩,⟨Z884,(R u48 Z2032 48),Z3794,Z5470⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5802 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 (R u93 Z1274 93) 121),Z2564,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R u71 Z362 71),Z6885,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1726,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z5030 u78 78)⟩,⟨⟨Z654,(R Z7568 u28 28),Z654,Z654⟩,(R (R Z1870 u104 104) u116 116),Z3390,(R (R Z5350 u90 90) u96 96)⟩,⟨Z961,Z2136,(R (R (R Z4088 u43 43) u78 78) u107 107),(R Z5596 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5645 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1049 u29 29),(R u76 Z2283 76),(R Z4290 u90 90)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6720,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1375,Z2658,(R (R Z4931 u78 78) u86 86)⟩,⟨⟨Z436,Z6940,Z436,Z436⟩,Z1760,(R u57 Z3022 57),(R (R (R Z5213 u43 43) u86 86) u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z7747 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1928,Z3506,(R (R (R (R Z5386 u43 43) u90 90) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5708 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1146 7),(R u48 Z2405 48),Z4364⟩,⟨⟨(R u7 Z316 7),Z6794,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1487 93),Z2683,(R Z4958 u78 78)⟩,⟨⟨(R Z545 u107 107),(R Z7077 u104 104),(R Z545 u107 107),(R Z545 u107 107)⟩,(R Z1817 u107 107),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5272 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z7824 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1990 7),Z3647,Z5443⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z4500 u117 117)⟩,⟨⟨Z334,(R Z6864 u104 104),Z334,Z334⟩,(R u65 Z1689 65),(R u63 Z2843 63),(R Z5007 u78 78)⟩,⟨⟨(R u76 Z593 76),(R Z7302 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1835,Z3357,(R Z5321 u90 90)⟩,⟨Z917,(R u48 Z2044 48),Z3824,(R (R Z5478 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5808 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u93 Z1280 93) 121),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4613 u43 43) u107 107)⟩,⟨⟨(R u71 Z368 71),Z6889,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1735,(R u57 Z2939 57),(R Z5042 u78 78)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z7590 u28 28),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1876,Z3422,(R Z5358 u90 90)⟩,⟨(R u84 Z999 84),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4116 u78 78),(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5666,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1082,Z2295,(R Z4304 u90 90)⟩,⟨⟨Z247,Z6732,Z247,Z247⟩,Z1387,(R Z2662 u116 116),(R (R Z4937 u78 78) u90 90)⟩,⟨⟨Z459,Z6976,Z459,Z459⟩,Z1765,(R u121 Z3046 121),(R (R Z5218 u86 86) u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z7752 u28 28) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3524,(R (R Z5393 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5715,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1161 71),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z4436 u43 43) u96 96) u107 107)⟩,⟨⟨(R u71 Z320 71),Z6811,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u63 Z1562 63),Z2735,(R Z4963 u78 78)⟩,⟨⟨(R u76 Z579 76),Z7127,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1821,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R Z5283 u43 43) u86 86) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z7844 u104 104) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1996 7),Z3663,Z5454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5774,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1207 u20 20),(R u57 Z2512 57),Z4544⟩,⟨⟨(R u7 Z338 7),Z6868,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1698 65),(R (R Z2875 u117 117) u127 127),(R Z5016 u78 78)⟩,⟨⟨(R u76 Z597 76),(R (R Z7448 u28 28) u104 104),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1846,Z3375,(R (R Z5340 u90 90) u96 96)⟩,⟨(R Z941 u20 20),Z2083,Z3868,Z5486⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5823,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2610 u116 116) u122 122),Z4644⟩,⟨⟨(R u1 Z392 1),Z6893,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1744,(R u57 Z2946 57),(R Z5049 u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z7594 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1893,Z3428,(R (R (R Z5364 u43 43) u90 90) u107 107)⟩,⟨(R u84 Z1007 84),Z2177,(R Z4232 u86 86),(R (R Z5613 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5675 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1129,Z2332,Z4324⟩,⟨⟨Z270,(R Z6746 u116 116),Z270,Z270⟩,Z1391,Z2668,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u76 Z481 76),Z7019,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1791 u43 43),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5239 u86 86) u96 96)⟩,⟨⟨Z754,(R (R Z7760 u28 28) u104 104),Z754,Z754⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3613,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5730,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1169 71),(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z4460 u96 96)⟩,⟨⟨(R u71 Z325 71),Z6818,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2825,(R (R Z4983 u78 78) u96 96)⟩,⟨⟨(R u76 Z583 76),(R Z7158 u104 104),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1826,Z3321,(R Z5301 u86 86)⟩,⟨Z864,(R u71 Z2019 71),Z3691,Z5465⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5790 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u121 Z2542 121),Z4580⟩,⟨⟨(R u7 Z342 7),(R (R Z6876 u104 104) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1704 65),Z2885,(R (R (R Z5024 u43 43) u78 78) u107 107)⟩,⟨⟨Z621,(R Z7491 u28 28),Z621,Z621⟩,(R (R Z1865 u104 104) u116 116),Z3384,(R (R Z5344 u90 90) u96 96)⟩,⟨(R u84 Z947 84),(R u121 Z2117 121),(R Z4074 u78 78),(R Z5499 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5858 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R (R Z1364 u28 28) u155 155),Z2620,(R Z4696 u117 117)⟩,⟨⟨(R u65 Z418 65),Z6897,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1751,(R u121 Z2956 121),(R (R Z5198 u86 86) u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z7692 u28 28) u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1902,Z3445,(R (R (R Z5373 u43 43) u90 90) u107 107)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2187 u110 110) u122 122),(R Z4248 u86 86),(R (R (R (R Z5621 u43 43) u96 96) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5638 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1030,Z2256,(R Z4268 u90 90)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6717,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1372,Z2655,(R (R Z4922 u78 78) u86 86)⟩,⟨⟨(R u65 Z428 65),Z6926,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1757,Z3018,(R (R Z5206 u86 86) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z7743 u28 28) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1923 u117 117),Z3501,(R (R (R Z5382 u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5693,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1141 7),(R (R Z2346 u110 110) u125 125),Z4348⟩,⟨⟨(R u7 Z306 7),Z6786,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 (R u76 Z1440 76) 84),Z2677,(R Z4954 u78 78)⟩,⟨⟨(R u76 Z520 76),(R Z7063 u104 104),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1814,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5259 u43 43) u86 86) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z7765 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1984 7),Z3642,(R Z5435 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5748 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,(R u48 Z2472 48),Z4492⟩,⟨⟨(R u71 Z331 71),Z6856,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u1 Z1666 1),(R u63 Z2839 63),(R Z4997 u78 78)⟩,⟨⟨(R u76 Z590 76),(R (R Z7285 u104 104) u116 116),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1831,Z3352,(R Z5317 u90 90)⟩,⟨(R u84 Z894 84),(R u48 Z2035 48),Z3799,(R (R Z5473 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1276 121),Z2576,(R (R (R Z4608 u43 43) u107 107) u117 117)⟩,⟨⟨(R u71 Z363 71),Z6886,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1729,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z5032 u78 78) u117 117)⟩,⟨⟨Z657,(R Z7578 u28 28),Z657,Z657⟩,Z1871,Z3412,(R Z5353 u90 90)⟩,⟨Z969,Z2151,(R Z4099 u78 78),(R (R (R Z5599 u43 43) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5648 u96 96) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1072 u86 86) u117 117),(R u76 Z2284 76),(R Z4292 u90 90)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6721 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1376,Z2659,(R (R Z4932 u78 78) u86 86)⟩,⟨⟨Z440,(R Z6941 u104 104),Z440,Z440⟩,Z1761,(R u63 (R u57 Z3029 57) 63),(R Z5214 u86 86)⟩,⟨⟨(R u71 Z740 71),(R (R Z7749 u28 28) u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1931,Z3517,(R (R (R Z5387 u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5711,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1148 7),(R u63 (R u48 Z2409 48) 63),(R Z4424 u96 96)⟩,⟨⟨(R u7 Z317 7),Z6795,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R u93 Z1499 93) u125 125),(R Z2689 u20 20),(R Z4960 u78 78)⟩,⟨⟨(R u76 Z576 76),(R Z7097 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1818,(R u63 Z3231 63),(R (R Z5273 u86 86) u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z7825 u104 104) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1992 7),Z3649,(R (R Z5445 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5758 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z4504⟩,⟨⟨(R u7 Z335 7),Z6865,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1692 65),Z2848,(R Z5010 u78 78)⟩,⟨⟨(R u76 Z594 76),Z7314,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1836,Z3359,(R Z5322 u90 90)⟩,⟨Z935,(R u48 Z2045 48),Z3825,Z5482⟩⟩,⟨⟨⟨Z141,(R (R Z5809 u43 43) u107 107),Z141,Z141⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4614 u43 43) u107 107)⟩,⟨⟨(R Z386 u104 104),Z6890,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1736,(R u57 Z2940 57),(R (R Z5043 u78 78) u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z7591 u28 28),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1877,Z3424,(R (R Z5359 u90 90) u117 117)⟩,⟨(R u84 Z1001 84),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4192 u86 86) u90 90),(R (R (R Z5608 u43 43) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5667,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1088,Z2310,(R Z4308 u90 90)⟩,⟨⟨Z267,Z6733,Z267,Z267⟩,Z1388,(R Z2663 u116 116),(R (R Z4940 u78 78) u90 90)⟩,⟨⟨(R Z461 u12 12),Z6986,(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1787 u43 43),(R u121 Z3048 121),(R (R Z5235 u86 86) u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z7753 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3546,(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5719 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1163 71),(R (R Z2449 u107 107) u112 112),(R Z4447 u96 96)⟩,⟨⟨(R u71 Z321 71),Z6812,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u63 Z1563 63),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4964 u78 78)⟩,⟨⟨(R u76 Z580 76),(R (R Z7132 u28 28) u104 104),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1823,Z3317,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z7846 u104 104) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1997 7),Z3665,Z5458⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5775 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1215 84),(R u57 Z2518 57),Z4548⟩,⟨⟨(R u7 Z339 7),(R Z6869 u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1700 65),(R (R Z2877 u117 117) u127 127),(R (R Z5017 u78 78) u117 117)⟩,⟨⟨(R u76 Z598 76),(R Z7469 u104 104),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1848,Z3378,(R (R Z5341 u90 90) u96 96)⟩,⟨(R Z942 u20 20),(R u57 Z2089 57),(R Z3906 u86 86),Z5494⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5824 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1341,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4676⟩,⟨⟨(R u1 Z396 1),Z6894,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1746,(R u57 Z2947 57),(R (R Z5052 u78 78) u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R Z7595 u28 28) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1894,Z3430,(R Z5367 u90 90)⟩,⟨(R u84 Z1008 84),(R (R Z2183 u110 110) u122 122),(R Z4236 u86 86),(R (R (R Z5617 u43 43) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5676 u43 43) u107 107) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1132 7),Z2336,Z4329⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6757,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1392,Z2669,(R (R Z4946 u78 78) u90 90)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z7020 u116 116),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1794,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5241 u86 86) u96 96)⟩,⟨⟨Z758,(R (R (R Z7761 u28 28) u104 104) u116 116),Z758,Z758⟩,(R (R Z1975 u110 110) u118 118),Z3632,(R (R Z5413 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5738,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1171 71),(R (R Z2453 u107 107) u127 127),Z4472⟩,⟨⟨(R u71 Z326 71),(R Z6841 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2826,(R (R Z4985 u78 78) u96 96)⟩,⟨⟨(R u76 Z585 76),(R (R Z7165 u104 104) u116 116),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1827,Z3322,(R Z5305 u86 86)⟩,⟨Z869,(R u71 Z2021 71),Z3696,Z5467⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5791 u43 43) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1239 57),(R u121 Z2547 121),Z4584⟩,⟨⟨(R u7 Z343 7),(R Z6879 u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1712,Z2888,(R (R (R (R Z5025 u43 43) u78 78) u107 107) u117 117)⟩,⟨⟨(R Z625 u29 29),(R Z7502 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,(R (R Z1867 u104 104) u116 116),Z3385,(R (R Z5346 u90 90) u96 96)⟩,⟨(R u84 Z950 84),(R u121 Z2119 121),(R Z4076 u78 78),(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5864 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1365 u28 28) u155 155),Z2623,Z4700⟩,⟨⟨(R u65 Z421 65),Z6898,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1752,(R u121 Z2957 121),(R (R (R (R Z5199 u43 43) u86 86) u90 90) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z7733 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1919,Z3446,(R Z5376 u90 90)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z2188 u110 110) u122 122),(R Z4253 u90 90),(R (R (R Z5622 u43 43) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5639 u96 96) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1044 u29 29),(R u48 Z2259 48),(R Z4272 u90 90)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1373,Z2656,(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R u65 Z430 65),(R Z6927 u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1758,(R u63 (R u57 Z3019 57) 63),(R Z5210 u86 86)⟩,⟨⟨(R u71 Z733 71),(R Z7744 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1924,Z3503,(R (R (R Z5384 u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5698 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1143 7),Z2401,Z4349⟩,⟨⟨(R u7 Z309 7),(R Z6788 u104 104),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u94 (R u93 Z1479 93) 94),Z2678,(R Z4956 u78 78)⟩,⟨⟨(R u76 Z522 76),Z7075,(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1815 u107 107),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5268 u43 43) u86 86) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z7766 u28 28) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1986 7),Z3644,(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5755 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1184,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z4496⟩,⟨⟨(R u71 Z332 71),(R Z6858 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u1 Z1672 1),(R u63 Z2840 63),(R Z5000 u78 78)⟩,⟨⟨(R u76 Z591 76),Z7300,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1832,Z3353,(R (R (R Z5318 u43 43) u90 90) u107 107)⟩,⟨(R u84 Z906 84),(R u48 Z2041 48),Z3800,(R (R Z5475 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5804 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1277 121),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4611 u43 43) u107 107)⟩,⟨⟨(R u71 Z365 71),Z6887,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1731,(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z5033 u78 78)⟩,⟨⟨Z663,(R Z7588 u28 28),Z663,Z663⟩,Z1873,Z3413,(R (R (R Z5354 u43 43) u90 90) u107 107)⟩,⟨(R u84 Z997 84),(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4104 u78 78),(R Z5602 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5658,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1077,(R u76 Z2288 76),(R Z4296 u90 90)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6726 u104 104),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1377,(R Z2660 u116 116),(R (R (R Z4933 u78 78) u86 86) u117 117)⟩,⟨⟨Z446,Z6953,Z446,Z446⟩,Z1762,(R u63 (R u57 Z3031 57) 63),(R Z5216 u86 86)⟩,⟨⟨(R u71 Z742 71),(R Z7750 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1937,Z3519,(R (R (R Z5388 u43 43) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5712,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1149 7),(R u63 (R u48 Z2411 48) 63),(R Z4428 u96 96)⟩,⟨⟨(R u71 Z318 71),Z6806,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1553,(R Z2691 u20 20),(R Z4961 u78 78)⟩,⟨⟨(R u76 Z577 76),Z7107,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1819,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R Z5279 u43 43) u86 86) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z7828 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),Z3651,Z5449⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5759 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1203 u20 20),Z2507,(R (R Z4520 u43 43) u107 107)⟩,⟨⟨(R u7 Z336 7),Z6866,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1694 65),Z2858,(R (R (R Z5012 u43 43) u78 78) u107 107)⟩,⟨⟨(R u76 Z595 76),(R Z7322 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1837,Z3372,(R (R Z5323 u90 90) u117 117)⟩,⟨(R Z938 u20 20),(R u48 Z2047 48),Z3854,Z5483⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5811 u43 43) u107 107) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4616 u43 43) u107 107)⟩,⟨⟨Z387,(R Z6891 u28 28),Z387,Z387⟩,Z1740,(R u57 Z2941 57),(R Z5045 u78 78)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z7592 u28 28) u104 104),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1879,Z3425,(R Z5360 u90 90)⟩,⟨(R u84 Z1002 84),Z2164,(R Z4208 u86 86),(R Z5611 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5672 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z2316 u46 46) u61 61) u173 173),Z4321⟩,⟨⟨Z268,Z6741,Z268,Z268⟩,Z1389,(R Z2664 u116 116),(R (R Z4941 u78 78) u90 90)⟩,⟨⟨(R Z462 u12 12),(R (R Z6996 u28 28) u104 104),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1788,(R u121 Z3059 121),(R (R Z5237 u86 86) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R Z7754 u28 28) u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1957,Z3547,(R Z5403 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5722 u43 43) u107 107),Z35,Z35⟩,(R u71 Z1165 71),(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z4448 u96 96)⟩,⟨⟨(R u71 Z322 71),(R Z6813 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1604 u96 96) u127 127),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4981 u78 78) u96 96)⟩,⟨⟨(R u76 Z581 76),(R Z7153 u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1824,Z3318,(R Z5290 u86 86)⟩,⟨(R u65 Z856 65),(R u71 Z2016 71),Z3689,Z5459⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5777,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1227 84),(R u121 Z2535 121),(R (R Z4556 u43 43) u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z6874 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1701 65),Z2878,(R (R (R Z5021 u43 43) u78 78) u107 107)⟩,⟨⟨Z599,(R Z7472 u116 116),Z599,Z599⟩,Z1853,Z3380,(R (R Z5342 u90 90) u96 96)⟩,⟨Z943,(R u57 Z2100 57),(R (R Z4056 u78 78) u86 86),(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5826,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1358,Z2613,Z4684⟩,⟨⟨(R u1 Z398 1),Z6895,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1749,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z7596 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1897,Z3441,(R Z5368 u90 90)⟩,⟨(R u84 Z1010 84),(R (R Z2185 u110 110) u122 122),(R (R Z4240 u86 86) u117 117),(R (R (R Z5619 u43 43) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5677 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),(R (R Z2342 u110 110) u125 125),Z4331⟩,⟨⟨(R Z295 u78 78),(R Z6759 u104 104),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u84 (R u76 Z1428 76) 84),Z2671,(R (R Z4947 u78 78) u90 90)⟩,⟨⟨Z493,(R Z7022 u104 104),Z493,Z493⟩,Z1797,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z5243 u86 86) u96 96) u117 117)⟩,⟨⟨(R u48 Z774 48),(R (R Z7762 u28 28) u104 104),(R u48 Z774 48),(R u48 Z774 48)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3633,(R Z5431 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5739 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1172 71),(R u48 Z2459 48),Z4474⟩,⟨⟨(R u71 Z327 71),(R (R Z6843 u28 28) u104 104),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u63 Z2827 63),(R (R Z4986 u78 78) u96 96)⟩,⟨⟨(R u76 Z587 76),(R Z7217 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1828,Z3323,(R (R Z5308 u86 86) u117 117)⟩,⟨Z873,(R u71 Z2022 71),Z3756,Z5468⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5793 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1244 57),(R u121 Z2548 121),(R (R Z4592 u43 43) u107 107)⟩,⟨⟨(R u7 Z344 7),(R Z6881 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1718,Z2897,(R (R (R Z5026 u43 43) u78 78) u107 107)⟩,⟨⟨(R u93 Z644 93),(R Z7525 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1868 u116 116),Z3386,(R (R Z5347 u90 90) u96 96)⟩,⟨(R u84 Z952 84),(R u121 Z2126 121),(R Z4080 u78 78),(R (R (R Z5589 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z6713,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,Z1368,Z2632,Z4704⟩,⟨⟨(R u65 Z422 65),(R Z6899 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1754,(R u121 Z2961 121),(R (R Z5202 u86 86) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z7736 u28 28) u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1920 u117 117),Z3447,(R Z5377 u90 90)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2242,(R Z4255 u90 90),(R (R (R Z5623 u43 43) u96 96) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17664 ok17664)
