import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32193 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119853881704455) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 1117012562409111604) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 134699301928968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574799) (lf 882806692772347936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 83569326751768) (lf 42334217805837) (lf 42334217805837)) (node (lf 1892519) (lf 105560230395968) (lf 1892519) (lf 1892519)) (node (lf 15906480325) (lf 1130512368456482842) (lf 15906480325) (lf 15906480325)) (lf 140754200461496)) (node (node (lf 10403094675) (lf 9150449837458353291292) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 125351439925320) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 134703329247300) (lf 53332287332425) (lf 53332287332425)) (lf 3277079)) (node (node (lf 101715631349909) (lf 9371864818334892130348) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 9371972930014716657754) (lf 16711622809) (lf 16711622809)) (node (lf 15504007363) (lf 999873890375893000) (lf 15504007363) (lf 15504007363)) (lf 1116976278524854279))) (node (node (node (lf 1335431) (lf 1144040757645852683) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 1144040757645852724) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 1130500272888872972) (lf 56629748359235) (lf 56629748359235)) (node (lf 1144046262788145326) (lf 7305676355290286866468) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 918828892453707908) (lf 9371900836136794882072) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882275464) (lf 1026926274868412480) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714443) (lf 137999447556128) (lf 16040714443) (lf 16040714443)) (lf 69826908110942)) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 8855392030659290234956) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083866) (lf 1130534361507938372) (lf 51683154083866) (lf 51683154083866)) (lf 3309863)) (node (node (lf 120407194837147) (lf 9150611975841031946284) (lf 120407194837147) (lf 120407194837147)) (node (lf 2089153) (lf 126450951569504) (lf 2089153) (lf 2089153)) (node (lf 1892455) (lf 8781316788803793485836) (lf 1892455) (lf 1892455)) (lf 94567060111404))) (node (node (node (lf 9463472261) (lf 7822194189957278826520) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1035930175722291258) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 138001058529300) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 1071957877793341482) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1035911484293300248) (lf 1695889) (lf 1695889)) (node (lf 102266125508770) (lf 9372026958916594040896) (lf 102266125508770) (lf 102266125508770)) (node (lf 1745107) (lf 134702523793446) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 8855473069064303984668) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 981901273442500692) (lf 1466419) (lf 1466419)) (node (lf 14832804045) (lf 1130534363252768862) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 17594132414484) (lf 954868679756480564) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526449) (lf 9372026978707803340900) (lf 12953526449) (lf 12953526449)) (node (lf 130857387704518) (lf 675621313871790100) (lf 130857387704518) (lf 130857387704518)) (lf 1116994970222804999))) (node (node (node (lf 1368199) (lf 1116976278525083672) (lf 1368199) (lf 1368199)) (node (lf 15369281699) (lf 1144016568389992506) (lf 15369281699) (lf 15369281699)) (node (lf 119860593524939) (lf 1130511268676403222) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007269) (lf 909834882774548548) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 981870486713958428) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 1080980466318344264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48384216432660) (lf 138000118513706) (lf 48384216432660) (lf 48384216432660)) (lf 3244301)) (node (node (lf 13745439023113) (lf 9150422824656682041388) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515687) (lf 1035944469642133588) (lf 1515687) (lf 1515687)) (node (lf 17114587343) (lf 7305631303900850290696) (lf 17114587343) (lf 17114587343)) (lf 3309929)) (node (node (lf 2214846487) (lf 139646433034292) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1130485978969063432) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860028488) (lf 828755799991205910) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 9060565064)))) (node (node (node (node (lf 286727) (lf 126452897726560) (lf 286727) (lf 286727)) (node (lf 53328528777241) (lf 7114326068) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 137997836943368) (lf 125908377182403) (lf 125908377182403)) (node (lf 110620845065368920025317422) (lf 1071957877122252832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017453136196747268) (lf 1080947480969412632) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11208532105) (lf 9150503900445091135552) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 1130534358689366042) (lf 5302214727) (lf 5302214727)) (lf 2105595)) (node (node (lf 14161207443) (lf 85768350007324) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 126450951569480) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 138002266783818) (lf 48933972287513) (lf 48933972287513)) (lf 3244315)) (node (node (lf 720660063086346376) (lf 954857686116761644) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959832602) (lf 9371981937213971415130) (lf 3959832602) (lf 3959832602)) (node (lf 57731139018789) (lf 5903624713299868942348) (lf 57731139018789) (lf 57731139018789)) (lf 918820090991050763))) (node (node (node (lf 1597603) (lf 6346382606463792283672) (lf 1597603) (lf 1597603)) (node (lf 864779649745649816) (lf 1117024657037197364) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027736542807803314182) (lf 1130514566540247052) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584202856) (lf 828759099599880230) (lf 7584202856) (lf 7584202856))) (node (node (lf 647185) (lf 9371927857734559154200) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 1026926275271098432) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174932173) (lf 1103475378200330276) (lf 16174932173) (lf 16174932173)) (lf 17249067231)) (node (node (lf 83418980840616371656237060) (lf 9150566931048665137180) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607919) (lf 1026932871938179148) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 134703462809670) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 120409073901723) (lf 9371981911925203976236) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532063) (lf 136347495776352) (lf 1532063) (lf 1532063)) (node (lf 57731273252903) (lf 828750301761896460) (lf 57731273252903) (lf 57731273252903)) (lf 1116987273641295879))) (node (node (node (lf 10000375941) (lf 774702705905336344) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 918836585008037946) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 134700107235348) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 891820490707484740) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 1080947480969691160) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 112156629106760) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1130514568285077542) (lf 1794259) (lf 1794259)) (lf 3260675)) (node (node (lf 10256524826167014998022) (lf 1116978477548781596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840787) (lf 9371927890719907987540) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 88521223397525) (lf 105560230330420) (lf 88521223397525) (lf 88521223397525)) (node (lf 17248559281) (lf 1144040757645885542) (lf 17248559281) (lf 17248559281)) (node (lf 1071983720075411622) (lf 828750302298767380) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 918839882200645643))) (node (node (node (lf 79791760533807327459983364) (lf 837753100017549336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369281669) (lf 9150620990736868098106) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1130525562327777302) (lf 42336231399437) (lf 42336231399437)) (lf 8523800679)) (node (node (lf 11879456905) (lf 85769020932124) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 1026940568519524424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364884) (lf 134702523875376) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303)) (node (node (lf 48929945346057) (lf 9150449846254446313516) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466519) (lf 1080980466318524500) (lf 1466519) (lf 1466519)) (node (lf 6510329944) (lf 747672310840082440) (lf 6510329944) (lf 6510329944)) (lf 3309935)) (node (node (lf 6375596055) (lf 1117004865827602484) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1130493675550572552) (lf 15235342531) (lf 15235342531)) (node (lf 60480320782378) (lf 6051252716781923729434) (lf 60480320782378) (lf 60480320782378)) (lf 1035940071326973963)))) (node (node (node (node (lf 548883) (lf 136348502524000) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 1035953265466703924) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 1130485979237498892) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 891800693055733792) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 918817893310365720) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589989) (lf 954868681233039424) (lf 12416589989) (lf 12416589989)) (node (lf 7449731143) (lf 1130496975696117792) (lf 7449731143) (lf 7449731143)) (lf 2105581)) (node (node (lf 1220629) (lf 1116978477548503068) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 131948912394312) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769369) (lf 16845832296) (lf 66526963769369) (lf 66526963769369)) (lf 3244321)) (node (node (lf 828750302635262088) (lf 8486484153190006341676) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550758555) (lf 9150666044325327929434) (lf 12550758555) (lf 12550758555)) (node (lf 57181383196708) (lf 6493920523659648335884) (lf 57181383196708) (lf 57181383196708)) (lf 1035913683047514123))) (node (node (node (lf 1409359877) (lf 8043483061248158040088) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 8043645209526441345082) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 1130534357749841932) (lf 15503843527) (lf 15503843527)) (node (lf 17248952559) (lf 909828290939273254) (lf 17248952559) (lf 17248952559))) (node (node (lf 385031) (lf 1080947480969609240) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 1035933474525855808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955221430416) (lf 138001058660388) (lf 131955221430416) (lf 131955221430416)) (lf 17249067249)) (node (node (lf 86321931657349) (lf 1080949679992864796) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 9150611993433217990732) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 1130525565817438282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244337)) (node (node (lf 981886983952629915) (lf 9150666019036560490540) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2089135) (lf 1035953265735155812) (lf 2089135) (lf 2089135)) (node (lf 65428391780391) (lf 738667311682322444) (lf 65428391780391) (lf 65428391780391)) (lf 9060483124))) (node (node (node (lf 13221666949) (lf 83567715975192) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338083) (lf 9150539925943575281722) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 107764488405060) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 9372062965723380514840) (lf 1187857) (lf 1187857)) (node (lf 26391299309580) (lf 1080976068271767624) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569875) (lf 1103512761730449446) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 10268893331) (lf 94562832252972) (lf 10268893331) (lf 10268893331)) (node (lf 12550824099) (lf 1080980466318442580) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 5903633718300100444168) (lf 69825498701855) (lf 69825498701855)) (lf 3178841)) (node (node (lf 121506840682637) (lf 116553870278708) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 1117024657037197418) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 7453250299084138692628) (lf 66528037642343) (lf 66528037642343)) (lf 105560230330379))) (node (node (node (lf 10268778629) (lf 9150422813661565763608) (lf 10268778629) (lf 10268778629)) (node (lf 1324083581831888902) (lf 1144016568390074426) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5167939596) (lf 1130534358420930582) (lf 5167939596) (lf 5167939596)) (lf 66528373178456)) (node (node (lf 1450129) (lf 7822257242551085383708) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 1144034160575987784) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 1130512369932877872) (lf 14967005383) (lf 14967005383)) (lf 3178773)) (node (node (lf 48930482233353) (lf 94564443029548) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581241) (lf 9372026969911710318676) (lf 1581241) (lf 1581241)) (node (lf 1859683) (lf 101164197412872) (lf 1859683) (lf 1859683)) (lf 3187075)) (node (node (lf 14966595743) (lf 1026937269984591924) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1103478674856214536) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7453232287984164061210) (lf 16175177901) (lf 16175177901)) (lf 1117009264881107028)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 1144039658134208564) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276495052932) (lf 1130494775330652172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 87967910264864) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 774704907479523460) (lf 8412670144302153367576) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 828759099600830600) (lf 8412697187890150195264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1827023) (lf 1130514567882424352) (lf 1827023) (lf 1827023)) (lf 1941725)) (node (node (lf 46731190542357) (lf 9371864809538799108124) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 1144046255204073544) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 134703328460868) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 1035922479141093420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542815) (lf 125351439925344) (lf 12953542815) (lf 12953542815)) (node (lf 1099008066820260004) (lf 7453151215494289850380) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116978478555529244))) (node (node (node (lf 2483134469) (lf 9150287705672744402968) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 954865381221662778) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1130496974890811412) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837104) (lf 1071957877524906022) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723245044590002182) (lf 1026904285038542872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 1080969471202246720) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 137999715991588) (lf 1728595) (lf 1728595)) (lf 17248952513)) (node (node (lf 702645114753925252) (lf 8855464061865049227292) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16174817457) (lf 9371981929517390020684) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956382669815962) (lf 16442523736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227973)) (node (node (lf 18143888236565) (lf 954865381221548084) (lf 18143888236565) (lf 18143888236565)) (node (lf 532528) (lf 1080989262411546724) (lf 532528) (lf 532528)) (node (lf 131407143526599) (lf 828759097855049740) (lf 131407143526599) (lf 131407143526599)) (lf 136347495333899))) (node (node (node (lf 319495) (lf 1026904284635496472) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 1035930175722487866) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1130494776001740822) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 111063023288394) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 116554675683400) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 138001058709546) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 1237139) (lf 1144008871808237612) (lf 1237139) (lf 1237139)) (node (lf 3557179412) (lf 1026937270387376212) (lf 3557179412) (lf 3557179412)) (node (lf 14967070927) (lf 6051252706886319079432) (lf 14967070927) (lf 14967070927)) (lf 3211615)) (node (node (lf 990878240020267148) (lf 126450682888244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570650179) (lf 1103458883646619656) (lf 5570650179) (lf 5570650179)) (node (lf 62129454227529) (lf 909808494495481876) (lf 62129454227529) (lf 62129454227529)) (lf 116557292929096))) (node (node (node (lf 221195) (lf 8412580072309605793816) (lf 221195) (lf 221195)) (node (lf 1368227) (lf 954868679756546112) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 1130496975293464602) (lf 13758980237) (lf 13758980237)) (lf 17181909236)) (node (node (lf 3422724115) (lf 864776895194464284) (lf 3422724115) (lf 3422724115)) (node (lf 11879702699) (lf 131948912312392) (lf 11879702699) (lf 11879702699)) (node (lf 14899888278) (lf 1130525564072607792) (lf 14899888278) (lf 14899888278)) (lf 3326229)) (node (node (lf 88520954929289) (lf 1116987273641525292) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 1117012562409160794) (lf 16711622809) (lf 16711622809)) (node (lf 106993846205060452603936802) (lf 882780300735184904) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 864774695634010123)) (node (node (lf 1302679) (lf 1117009263874179124) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 1103489669972656136) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 828753601639006240) (lf 1957999) (lf 1957999)) (lf 119853210615815))))) (node (node (node (node (node (lf 155653) (lf 1117012562409111563) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 1144034160575987764) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115943859833552900) (lf 137997836812296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438324327) (lf 891813892027105312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 80999653353768227677749252) (lf 1026904284635660312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 1080969471201968192) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 1130514567479771162) (lf 13758931085) (lf 13758931085)) (lf 2089211)) (node (node (lf 12013707411) (lf 918820090991411228) (lf 12013707411) (lf 12013707411)) (node (lf 1433771) (lf 1080989262411497544) (lf 1433771) (lf 1433771)) (node (lf 66526963769429) (lf 134703463465030) (lf 66526963769429) (lf 66526963769429)) (lf 3293463)) (node (node (lf 101715094446217) (lf 954857685445673004) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1035947768177016922) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 74773770731528) (lf 15504007331) (lf 15504007331)) (lf 1116976278524854283))) (node (node (node (lf 1597575) (lf 131948912394247) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 131948912394292) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630151028807) (lf 134702523580428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144045712428351662) (lf 828759099465662500) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 139275) (lf 981868288093667352) (lf 139275) (lf 139275)) (node (lf 101166882259080) (lf 1035933474257371200) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972615) (lf 1103512761327796256) (lf 14966972615) (lf 14966972615)) (lf 8523792494)) (node (node (lf 83417800140907063963435012) (lf 9371900838335818137628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 9150539935839179931724) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154018330) (lf 1130514570432561222) (lf 51683154018330) (lf 51683154018330)) (lf 3326247)) (node (node (lf 102814874558611) (lf 1035922479409578028) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114341551) (lf 1080990361923141728) (lf 17114341551) (lf 17114341551)) (node (lf 65428391796839) (lf 6051225687487578062860) (lf 65428391796839) (lf 65428391796839)) (lf 94567060471852))) (node (node (node (lf 10000343173) (lf 8043555118842196099096) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 1080966172667084858) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 1103489670777962516) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 909820590197129258) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 8855473066865280729112) (lf 1302663) (lf 1302663)) (node (lf 102266259726498) (lf 9372062987713613070400) (lf 102266259726498) (lf 102266259726498)) (node (lf 14698586323) (lf 138001058676774) (lf 14698586323) (lf 14698586323)) (lf 3219847)) (node (node (lf 954848893111279748) (lf 9150620974244193681436) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3959857203) (lf 8412697198885266473044) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 134706147213416) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 17594132414476) (lf 981890277923356724) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526433) (lf 9372063007504822370404) (lf 12953526433) (lf 12953526433)) (node (lf 130857387704486) (lf 6051225691885624573972) (lf 130857387704486) (lf 130857387704486)) (lf 1116994970222805003))) (node (node (node (lf 1630343) (lf 1143997876691959832) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 9150611983537613340730) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 1130512368188047382) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007253) (lf 107759119564868) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 85768349843484) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 1117009263874179144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 1130525563669954602) (lf 117112149942421) (lf 117112149942421)) (lf 3260685)) (node (node (lf 48929945346069) (lf 864785691287486508) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515671) (lf 8855473099850629562452) (lf 1515671) (lf 1515671)) (node (lf 17114587295) (lf 720650713075810312) (lf 17114587295) (lf 17114587295)) (lf 3342697)) (node (node (lf 6375612447) (lf 954875276826345524) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1130488177992351752) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 101165136805910) (lf 61030076604459) (lf 61030076604459)) (lf 136347495497735)))) (node (node (node (node (lf 286731) (lf 126450683084811) (lf 286731) (lf 286731)) (node (lf 35736342732817) (lf 131948912312372) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377247941) (lf 1103512759717183496) (lf 125908377247941) (lf 125908377247941)) (node (lf 110621361578709332299202606) (lf 7305793446681575456800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95118293082253) (lf 1116976278525247512) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 954868680561950784) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 1130493677161185312) (lf 6375989323) (lf 6375989323)) (lf 2056429)) (node (node (lf 12013756563) (lf 1026906483658915868) (lf 12013756563) (lf 12013756563)) (node (lf 1958063) (lf 1080990361923141704) (lf 1958063) (lf 1958063)) (node (lf 66526426865689) (lf 16443179096) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 828750302635278484) (lf 9150539918246993887276) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959767066) (lf 1080983764853407834) (lf 3959767066) (lf 3959767066)) (node (lf 57181383442500) (lf 6051198665889813790732) (lf 57181383442500) (lf 57181383442500)) (lf 954848891969896476))) (node (node (node (lf 873787397950718084) (lf 702645108243398680) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 864779649745649808) (lf 1144046255204073524) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736546106405347334) (lf 134699570364428) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129789796400) (lf 8781442903887011250214) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 253963) (lf 1026904284635856920) (lf 253963) (lf 253963)) (node (lf 58827831877675) (lf 8855464081656258527296) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174915729) (lf 1130496975964553252) (lf 16174915729) (lf 16174915729)) (lf 17114718431)) (node (node (lf 86321931657363) (lf 1026906483659112476) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 1117004865827766348) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 138001997692998) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 120409073868947) (lf 1080958476085968940) (lf 120409073868947) (lf 120409073868947)) (node (lf 2089147) (lf 139646433312864) (lf 2089147) (lf 2089147)) (node (lf 61029808365639) (lf 7231844329804901122060) (lf 61029808365639) (lf 61029808365639)) (lf 1116987273641295883))) (node (node (node (lf 11074117765) (lf 9150359763266782461976) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 9150503897146556252218) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 134700107366420) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007267) (lf 909834889216999492) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1116976278525526040) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1026932871938015304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1130525563401519142) (lf 1728707) (lf 1728707)) (lf 3285391)) (node (node (lf 1252013892092182534) (lf 1144000075715657756) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1532083) (lf 1026937269984690260) (lf 1532083) (lf 1532083)) (node (lf 53332690034767) (lf 5903624711100845686792) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 88521223397517) (lf 1116998268757737524) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248559265) (lf 9150666050922397696102) (lf 17248559265) (lf 17248559265)) (node (lf 62129454243941) (lf 720657310145576980) (lf 62129454243941) (lf 62129454243941)) (lf 954868679756480523))) (node (node (node (lf 9740205138888510980100) (lf 8412553050711841521688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 9371981919621785370682) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167988804) (lf 134700241584150) (lf 5167988804) (lf 5167988804)) (lf 1684415537923154022)) (node (node (lf 1187977) (lf 1116978477548339228) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 1035947767908483144) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 138001058758704) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 18143619751945) (lf 918828887084433452) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013854871) (lf 1117009263874359380) (lf 12013854871) (lf 12013854871)) (node (lf 53332622901280) (lf 882806691161735176) (lf 53332622901280) (lf 53332622901280)) (lf 3342703)) (node (node (lf 10805829787) (lf 1144026463994478644) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (node (lf 58830449360938) (lf 828750302701420570) (lf 58830449360938) (lf 58830449360938)) (lf 112157300195339)))) (node (node (node (node (lf 548899) (lf 136347495694347) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 125351439925300) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276964839618) (lf 1130488178260787212) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507192058031) (lf 891800694129475616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 9150503878454858579992) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879620745) (lf 9150539929242110165056) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 1130500274231050272) (lf 7449862223) (lf 7449862223)) (lf 2105565)) (node (node (lf 29139004465171) (lf 1144000075715379228) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 136347495776328) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426767385) (lf 134706147819630) (lf 66526426767385) (lf 66526426767385)) (lf 3277089)) (node (node (lf 1269787) (lf 981879283881033772) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 9372026973210245202010) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 125909316706469) (lf 828743704692031500) (lf 125909316706469) (lf 125909316706469)) (lf 85769020735499))) (node (node (node (lf 2483101701) (lf 702645111196188696) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 864793389479493690) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1130485979774369812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194289) (lf 101166210547750) (lf 16175194289) (lf 16175194289))) (node (node (lf 385055) (lf 1116976278525444120) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 8855473088855513284672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221430416) (lf 1130514568150859812) (lf 131955221430416) (lf 131955221430416)) (lf 17249067201)) (node (node (lf 117108525703317) (lf 1116978477548699676) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 1035940071595622476) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 138002266128458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 981886983818403986) (lf 9372026947921477763116) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2089119) (lf 8855473108646722584676) (lf 2089119) (lf 2089119)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (lf 125353386082356))) (node (node (node (lf 13221798021) (lf 954846689523826712) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404707) (lf 981886980462428218) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385855918090) (lf 1130491477466808342) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 108863999901766) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 774704902646890524) (lf 1140957193) (lf 1140957193)) (node (lf 24741830492172) (lf 1117004865827602504) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 10268893331) (lf 94564442865708) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 1117009263874277460) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451359) (lf 828744803935240200) (lf 69825364451359) (lf 69825364451359)) (lf 3227993)) (node (node (lf 720662262378037388) (lf 119852807815220) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 1144046255204073578) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 7453277320681902964756) (lf 62129454243913) (lf 62129454243913)) (lf 1080969471201902603))) (node (node (node (lf 10268844169) (lf 864774696171208728) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 9150666026733141884986) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980293) (lf 1130491477735243802) (lf 13758980293) (lf 13758980293)) (lf 8121139304)) (node (node (lf 1204243) (lf 8043618171436002656284) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 125351037239368) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 1130514568956166192) (lf 14161600663) (lf 14161600663)) (lf 3195157)) (node (node (lf 88520954929301) (lf 1026915279751938092) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 9372062998708729348180) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 10671579287) (lf 1035944469373550644) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 1130500272620437512) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676941) (lf 765696606027989018) (lf 15906676941) (lf 15906676941)) (lf 1117009263874179083)))) (node (node (node (node (lf 1335429) (lf 126450951569419) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 126450951569460) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 1103475376589717516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 828753601907441700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918820095555379332) (lf 8486457120597125791768) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166882275492) (lf 981890278997311552) (lf 101166882275492) (lf 101166882275492)) (node (lf 1958095) (lf 134700912541728) (lf 1958095) (lf 1958095)) (lf 1153058959936815324)) (node (node (lf 46732801155093) (lf 8043735265026314502172) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 1144050653250650184) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1103503967650562116) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 94565114314796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341563) (lf 1080989262411497568) (lf 17114341563) (lf 17114341563)) (node (lf 1099004218327990436) (lf 666609716570521612) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116978477548142603))) (node (node (node (lf 2483200005) (lf 9371648634557661675544) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 981886979388538938) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 1103478675661520916) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 828759099868315690) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 8855464059666025971736) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 1116998268758081600) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 1130534359360454692) (lf 6107603027) (lf 6107603027)) (lf 1157564758855909568)) (node (node (lf 7822122132367603810436) (lf 9150611967044938924060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 1117004865827848268) (lf 16174686353) (lf 16174686353)) (node (lf 14832853205) (lf 138004682096728) (lf 14832853205) (lf 14832853205)) (lf 3260741)) (node (node (lf 18143888236557) (lf 102261024309300) (lf 18143888236557) (lf 18143888236557)) (node (lf 532512) (lf 1117018059967381604) (lf 532512) (lf 532512)) (node (lf 131407143526567) (lf 7305703363693911605260) (lf 131407143526567) (lf 131407143526567)) (lf 139646432870411))) (node (node (node (lf 581639) (lf 1035911484024455192) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 102261695709242) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 1130496975025029142) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 130854232637544) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 1026937269984591944) (lf 95119232770189) (lf 95119232770189)) (node (lf 48384216547396) (lf 1130511270018580522) (lf 48384216547396) (lf 48384216547396)) (lf 3326217)) (node (node (lf 1302679) (lf 837764093523214380) (lf 1302679) (lf 1302679)) (node (lf 29140413874196) (lf 8855464092651374805076) (lf 29140413874196) (lf 29140413874196)) (node (lf 17114587355) (lf 6493974564656153624584) (lf 17114587355) (lf 17114587355)) (lf 3318163)) (node (node (lf 990879889489035404) (lf 7114129460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6644392003) (lf 1130480481410842632) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738633) (lf 720658409657204758) (lf 66527500738633) (lf 66527500738633)) (lf 9060483144))) (node (node (node (lf 352267) (lf 9150449835259330035736) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 105559559307328) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1130500273828397082) (lf 112713566560397) (lf 112713566560397)) (lf 140754200461496)) (node (node (lf 5570207763) (lf 8043645193033766928412) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 136347495694408) (lf 11879702695) (lf 11879702695)) (node (lf 14094483606) (lf 134701986414640) (lf 14094483606) (lf 14094483606)) (lf 3162391)) (node (node (lf 101715631349911) (lf 1144008871808401452) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526425) (lf 1144034160576036954) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 891787498916200456) (lf 15504023779) (lf 15504023779)) (lf 83571943997464)) (node (node (lf 14966579351) (lf 1144030862041055284) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1103490769484300296) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 747685504979615776) (lf 62129856929895) (lf 62129856929895)) (lf 119855827910746))))) (node (node (node (node (node (lf 286725) (lf 1144034160575987723) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 125351037239348) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289283) (lf 1130525561388253192) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324303) (lf 909828290536620064) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000833945388945089052676) (lf 1035911484024619032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 1116998268757803072) (lf 11879637157) (lf 11879637157)) (node (lf 8707854107422429315212) (lf 1130525562596212762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056411)) (node (node (lf 14161191059) (lf 954848888547246108) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 1117018059967332424) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 138001998348358) (lf 53332287332377) (lf 53332287332377)) (lf 3162395)) (node (node (lf 101715631349897) (lf 8412670155297269645356) (lf 101715631349897) (lf 101715631349897)) (node (lf 32439015923739) (lf 8855473103149164445786) (lf 32439015923739) (lf 32439015923739)) (node (lf 1035953273856082082) (lf 5534689831825006821388) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 774704900767711243))) (node (node (node (lf 1335443) (lf 139646433312779) (lf 1335443) (lf 1335443)) (node (lf 7084274890716363292816) (lf 136347495776308) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027628456416746422278) (lf 138001058463756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974385) (lf 7305703376888051138596) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 981868288764755992) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1116998268757999680) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1130534359092019232) (lf 16040714439) (lf 16040714439)) (lf 8523792478)) (node (node (lf 83418980732527781374738436) (lf 981870487116922908) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 9371900864724097204300) (lf 12953460911) (lf 12953460911)) (node (lf 50033282596890) (lf 134703462678598) (lf 50033282596890) (lf 50033282596890)) (lf 3162411)) (node (node (lf 120407060603027) (lf 8855473077860397006892) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341535) (lf 1117019159478976608) (lf 17114341535) (lf 17114341535)) (node (lf 61029942616135) (lf 828747003226963980) (lf 61029942616135) (lf 61029942616135)) (lf 94564442800139))) (node (node (node (lf 11074084997) (lf 774702705234247704) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 1116994970222919738) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 1103490770289606676) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 1071957878195994672) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 9150620972045170425880) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 954875276826345544) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1103490771497566246) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 1237015) (lf 9371981903129110954012) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 8486484175180238897236) (lf 3557187619) (lf 3557187619)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 15944663597068) (lf 105559559241780) (lf 15944663597068) (lf 15944663597068)) (node (lf 17248559289) (lf 1080990361923174502) (lf 17248559289) (lf 17248559289)) (node (lf 127008761233574) (lf 828747003763834900) (lf 127008761233574) (lf 127008761233574)) (lf 1144016568389681163))) (node (node (node (lf 1122313) (lf 837753098406936600) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 1035930175990972474) (lf 11611185285) (lf 11611185285)) (node (lf 119860593516738) (lf 1130514567211335702) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523817079) (lf 999907975236354118) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187981) (lf 1026906483658752028) (lf 1187981) (lf 1187981)) (node (lf 1062946280693907596) (lf 1144030862041055304) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 138000118644778) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 18143619768329) (lf 7822284272944942678060) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416508055) (lf 9150621005030519259220) (lf 12416508055) (lf 12416508055)) (node (lf 1144036915530023070) (lf 720650714149552136) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244399)) (node (node (lf 2080595991) (lf 981896874993221684) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1130491476527284232) (lf 13624729795) (lf 13624729795)) (node (lf 60480320979018) (lf 1071957876451164182) (lf 60480320979018) (lf 60480320979018)) (lf 136348502523976)))) (node (node (node (node (lf 548875) (lf 7114326027) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 136347495694388) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1130534357481406472) (lf 117111747289221) (lf 117111747289221)) (node (lf 110621361574202983892762670) (lf 882793494874718240) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112710479126669) (lf 1143997876692123672) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 8412670166292385923136) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 1103473178908606496) (lf 7449731147) (lf 7449731147)) (lf 2056413)) (node (node (lf 14161240211) (lf 1035913683047874588) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1117019159478976584) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 138003608961118) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 828746454143238280) (lf 9371900847131911159852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 32438948806682) (lf 1117012562409242714) (lf 32438948806682) (lf 32438948806682)) (node (lf 57181383442468) (lf 6124985642184786214924) (lf 57181383442468) (lf 57181383442468)) (lf 981870486713761803))) (node (node (node (lf 1089541) (lf 6862891440528599253016) (lf 1089541) (lf 1089541)) (node (lf 864779649745617040) (lf 1144050653250650164) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736546106338197510) (lf 1130525561656688652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584202800) (lf 882806693175001126) (lf 7584202800) (lf 7584202800))) (node (node (lf 385035) (lf 1035911484024815640) (lf 385035) (lf 385035)) (node (lf 58827831894059) (lf 9150611986836148224064) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107815116) (lf 1103478676735262756) (lf 16107815116) (lf 16107815116)) (lf 1153061709118554334)) (node (node (lf 117108257235091) (lf 1035913683048071196) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 1144026463994642508) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 1103512763877933126) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 837756402579759250) (lf 1116987273641803820) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114292399) (lf 1117024657037197408) (lf 17114292399) (lf 17114292399)) (node (lf 61029808365607) (lf 828752500785184780) (lf 61029808365607) (lf 61029808365607)) (lf 105557411659787))) (node (node (node (lf 13221601413) (lf 9371720692151699734552) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 954865382027067450) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 137998642249748) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 107764488273988) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 9150666008041444212760) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1035940071326974024) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 134701315325990) (lf 1728659) (lf 1728659)) (lf 3318163)) (node (node (lf 1252017190694215686) (lf 9150666010240467468316) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1466531) (lf 1035944469373648980) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 828743704423596040) (lf 69825498701915) (lf 69825498701915)) (lf 3260747)) (node (node (lf 86322065875085) (lf 1144019866924613684) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 9372026979807314968678) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755045) (lf 7453223277486374420500) (lf 66527500755045) (lf 66527500755045)) (lf 981890277923356683))) (node (node (node (lf 9740205143286557491204) (lf 8486340027006813945880) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1026915284114751620) (lf 1080966172667363386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167988748) (lf 137998776467478) (lf 5167988748) (lf 5167988748)) (lf 2039929)) (node (node (lf 11879587985) (lf 1144000075715215388) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 1080983764853276744) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1103489672657010736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 48930482233365) (lf 954857684640268332) (lf 48930482233365) (lf 48930482233365)) (node (lf 1368215) (lf 1144030862041235540) (lf 1368215) (lf 1368215)) (node (lf 6510329888) (lf 891813890416492552) (lf 6510329888) (lf 6510329888)) (lf 3162487)) (node (node (lf 10805829783) (lf 981901273039798324) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1130494775062216712) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 7453223280784909303834) (lf 16175177957) (lf 16175177957)) (lf 116557293027412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433230859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1080989262411497524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284410613892) (lf 1130491476795719692) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203907735759) (lf 8781541979780278698016) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552835717) (lf 8043735262827291246616) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416491657) (lf 9371900858127027437632) (lf 12416491657) (lf 12416491657)) (node (lf 1695947) (lf 138001058627616) (lf 1695947) (lf 1695947)) (lf 2007277)) (node (node (lf 46732801122323) (lf 7822338307344378200092) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 139646433312840) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691792317210304249880) (lf 138004682702958) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195173)) (node (node (lf 50031738724379) (lf 9150566939844758159404) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581243) (lf 9372063002007264231514) (lf 1581243) (lf 1581243)) (node (lf 130307497435301) (lf 7231790286609372577804) (lf 130307497435301) (lf 130307497435301)) (lf 1080949679992307723))) (node (node (node (lf 4630585349) (lf 8412417942723020161048) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 9150449853951027707962) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 1130491477332590612) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177905) (lf 999900283486847014) (lf 16175177905) (lf 16175177905))) (node (node (lf 647199) (lf 1143997876692320280) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 9150620994035402981440) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16107815056) (lf 134701180977188) (lf 16107815056) (lf 16107815056)) (lf 17249018097)) (node (node (lf 117108257235077) (lf 1144000075715575836) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 8855473095452583051340) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029609626) (lf 1130534361910591562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178821)) (node (node (lf 981886983952621714) (lf 9372062976718496792620) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019870952046750) (lf 9150621013826612281444) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 4058752127208773959718) (lf 828755799320117260) (lf 4058752127208773959718) (lf 4058752127208773959718)) (lf 9060565044))) (node (node (node (lf 73735) (lf 981868287690702872) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 9150566947541339553850) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 1130493676490096662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 108864000032838) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 8043555121041219354652) (lf 2214731789) (lf 2214731789)) (node (lf 26391299260428) (lf 1144026463994478664) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933972369429) (lf 1103478677137915946) (lf 48933972369429) (lf 48933972369429)) (lf 3227913)) (node (node (lf 10671562903) (lf 94565113954348) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 1144030862041153620) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913153249393756454942) (lf 675614716802023432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277145)) (node (node (lf 990879889489084564) (lf 6443040820) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 1144050653250650218) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 101165002588180) (lf 66527500755017) (lf 66527500755017)) (lf 1116998268757737483))) (node (node (node (lf 684626317392527492) (lf 8043645190834743672856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1324114368157466630) (lf 9372062984415078187066) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14832738507) (lf 1130493676758532122) (lf 14832738507) (lf 14832738507)) (lf 8121139288)) (node (node (lf 1543675923) (lf 837755299040804892) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 126450683084872) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 134701986283568) (lf 14966907031) (lf 14966907031)) (lf 3227925)) (node (node (lf 84122774184073) (lf 1035922479140896812) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515673) (lf 1026940568519573594) (lf 1515673) (lf 1515673)) (node (lf 7181475939) (lf 7305793433487435923464) (lf 7181475939) (lf 7181475939)) (lf 702645106632753163)) (node (node (lf 1302683) (lf 116555346772020) (lf 1302683) (lf 1302683)) (node (lf 46734412128323) (lf 134702523547656) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676909) (lf 882806692369694746) (lf 15906676909) (lf 15906676909)) (lf 1144030862041055239)))) (node (node (node (node (lf 1597573) (lf 1080990361923141643) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 1080990361923141684) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026937276964839556) (lf 1130496974353940492) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1144046262788341934) (lf 828755800930730020) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918828891648401540) (lf 954846691000483864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768164659336) (lf 8855419045659984740416) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 1130525562998865952) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 46731190509573) (lf 8412670146501176623132) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914795126800) (lf 954875277631717452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 1130525565414785092) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)) (node (node (lf 87421711769747) (lf 1116987273641721900) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581231) (lf 1117018059967332448) (lf 1581231) (lf 1581231)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1144000075715018763))) (node (node (node (lf 4630683653) (lf 774702702281457688) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 102261024423994) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1130500273425743892) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7305703380186586021930) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 9150611964845915668504) (lf 1302673) (lf 1302673)) (node (lf 95669055742114) (lf 1144019866924957760) (lf 95669055742114) (lf 95669055742114)) (node (lf 5704933443) (lf 1130496976098770982) (lf 5704933443) (lf 5704933443)) (lf 3162371)) (node (node (lf 954848893111279762) (lf 9371972895929856196636) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132504104607889) (lf 9150666036628746534988) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853197) (lf 134705073422430) (lf 14832853197) (lf 14832853197)) (lf 3342661)) (node (node (lf 15944730714125) (lf 1116994970222805044) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 1144039658134257764) (lf 4362469408) (lf 4362469408)) (node (lf 127008828350631) (lf 5903633724897170210836) (lf 127008828350631) (lf 127008828350631)) (lf 864793387331960843))) (node (node (node (lf 1122439) (lf 83569997676568) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 1080966172667281466) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300482) (lf 1130500273559961622) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1126034062429536434) (lf 891820484265033796) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3288604689) (lf 85766739230748) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 1035944469373550664) (lf 130303739125901) (lf 130303739125901)) (node (lf 48384216547348) (lf 1130512369530224682) (lf 48384216547348) (lf 48384216547348)) (lf 3178765)) (node (node (lf 1253401) (lf 837764095133827116) (lf 1253401) (lf 1253401)) (node (lf 3557064724) (lf 9150611997831264501844) (lf 3557064724) (lf 3557064724)) (node (lf 14967070879) (lf 828750301493461000) (lf 14967070879) (lf 14967070879)) (lf 3342687)) (node (node (lf 1302559) (lf 131948912115764) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 720658410730946582) (lf 66528037642313) (lf 66528037642313)) (lf 126452897726536))) (node (node (node (lf 614411) (lf 954846689523990552) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 1026926274868215872) (lf 1433767) (lf 1433767)) (node (lf 130305886871693) (lf 138001058578458) (lf 130305886871693) (lf 130305886871693)) (lf 140754200461496)) (node (node (lf 1812127763) (lf 864776896805077020) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 139646433230920) (lf 1450159) (lf 1450159)) (node (lf 14899789974) (lf 138000521297968) (lf 14899789974) (lf 14899789974)) (lf 3211543)) (node (node (lf 101715094462601) (lf 918828888426643500) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 8486529214475047567450) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 891787499989942280) (lf 15369789635) (lf 15369789635)) (lf 83571944194072)) (node (node (lf 1826975) (lf 119853210615860) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 1130512367248523272) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 7231916398394055458848) (lf 69826572574827) (lf 69826572574827)) (lf 119853210615819))))) (node (node (node (node (node (lf 548869) (lf 125353386082400) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 126450683084852) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 134699302060040) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324271) (lf 101165808025632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81000834017446539126980612) (lf 83569997840408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 1144019866924679232) (lf 12416508069) (lf 12416508069)) (node (lf 1695823) (lf 137999044902938) (lf 1695823) (lf 1695823)) (lf 2056379)) (node (node (lf 10403111059) (lf 981870486714122268) (lf 10403111059) (lf 10403111059)) (node (lf 1433767) (lf 1144039658134208584) (lf 1433767) (lf 1433767)) (node (lf 66526426865737) (lf 134703731900490) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 6789122479188201341064) (lf 8486457131592242069548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959832618) (lf 9150621008329054142554) (lf 3959832618) (lf 3959832618)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (lf 864776894657298443))) (node (node (node (lf 1597587) (lf 1144050653250650123) (lf 1597587) (lf 1597587)) (node (lf 725166411895472272) (lf 139646433312820) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217785703672605851654) (lf 1130512367516958732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856913457) (lf 828755801064947750) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385041) (lf 9150566928849641881624) (lf 385041) (lf 385041)) (node (lf 25841543503907) (lf 8486529200181396406336) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040845519) (lf 1130494776941264932) (lf 16040845519) (lf 16040845519)) (lf 8523726942)) (node (node (lf 83418980840614172431630340) (lf 8855419025868775440412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174686383) (lf 9150566957436944203852) (lf 16174686383) (lf 16174686383)) (node (lf 122610379350171) (lf 1130525565549002822) (lf 122610379350171) (lf 122610379350171)) (lf 3195179)) (node (node (lf 120409073885339) (lf 9150620983040286703660) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532079) (lf 1144040757645852768) (lf 1532079) (lf 1532079)) (node (lf 61029942616103) (lf 6051252709085342334988) (lf 61029942616103) (lf 61029942616103)) (lf 94565113888779))) (node (node (node (lf 13221568645) (lf 8486276976612030644248) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 1144016568389795898) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1130514567077117972) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 1071953475720249392) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695879) (lf 9371981900930087698456) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 981896874993221704) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (lf 3252619)) (node (node (lf 10256524826167014998022) (lf 1080949679992946716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 9150566961834990714964) (lf 3557187603) (lf 3557187603)) (node (lf 995415378645057692) (lf 5903588682303826657288) (lf 995415378645057692) (lf 995415378645057692)) (lf 3293511)) (node (node (lf 17594132365324) (lf 1026926274868150324) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953460897) (lf 1117019159479009382) (lf 12953460897) (lf 12953460897)) (node (lf 130857387475110) (lf 6051252713483388846100) (lf 130857387475110) (lf 130857387475110)) (lf 105562176553024))) (node (node (node (lf 9739988966106397196292) (lf 7822257240352062128152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 8855473085556978401338) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 134700241453078) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 108858631192646) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1035913683047710748) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 119853210615880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364932) (lf 1130534359763107882) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 48930482233367) (lf 8043645201829859950636) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466535) (lf 9371981933915436531796) (lf 1466535) (lf 1466535)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337)) (lf 3285391)) (node (node (lf 6375596059) (lf 112156629106740) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1103472077786349576) (lf 14161600707) (lf 14161600707)) (node (lf 60480320978986) (lf 82470352125974) (lf 60480320978986) (lf 60480320978986)) (lf 139647037456456)))) (node (node (node (node (lf 286739) (lf 131948912312331) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 139646433230900) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 1130484879725854732) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203907735783) (lf 8781532972581023940640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552868493) (lf 7822338305145354944536) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508041) (lf 8486457142587358347328) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 1130494776672829472) (lf 6375989319) (lf 6375989319)) (lf 2105589)) (node (node (lf 7748434236364146507923) (lf 1080949679992668188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1144040757645852744) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 16443179112) (lf 53332287234073) (lf 53332287234073)) (lf 3211553)) (node (node (lf 828750302635278472) (lf 981879283209945132) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824107) (lf 1144034160576118874) (lf 12550824107) (lf 12550824107)) (node (lf 55531914428452) (lf 6272559594774731063308) (lf 55531914428452) (lf 55531914428452)) (lf 85768349646859))) (node (node (node (lf 872488965) (lf 702645109585575960) (lf 872488965) (lf 872488965)) (node (lf 864779649611399312) (lf 864793387868880954) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15503777987) (lf 137998105378828) (lf 15503777987) (lf 15503777987)) (node (lf 7584153648) (lf 891813892429758502) (lf 7584153648) (lf 7584153648))) (node (node (lf 253959) (lf 83569998037016) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 9371972915721065496640) (lf 58827831861283) (lf 58827831861283)) (node (lf 13826097296) (lf 1130500274499485732) (lf 13826097296) (lf 13826097296)) (lf 17249067257)) (node (node (lf 117108525670547) (lf 85769021292572) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 8486529206778466173004) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 1130534361642156102) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 981871590655615122) (lf 1144008871808679980) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114292383) (lf 1144050653250650208) (lf 17114292383) (lf 17114292383)) (node (lf 65428391780423) (lf 7305649320498383061004) (lf 65428391780423) (lf 65428391780423)) (lf 116557292929076))) (node (node (node (lf 11074183301) (lf 837753097467363352) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 8486457139288823463994) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 999906881764573252) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318982) (lf 9372026936926361485336) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26391299309604) (lf 112157300195400) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569923) (lf 137999850209318) (lf 14698569923) (lf 14698569923)) (lf 3326211)) (node (node (lf 1252017190627065862) (lf 9372062967922403770396) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466515) (lf 116555346870356) (lf 1466515) (lf 1466515)) (node (lf 69825498701903) (lf 666607517547266056) (lf 69825498701903) (lf 69825498701903)) (lf 3342667)) (node (node (lf 88521223348365) (lf 112155286896692) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027619828400288) (lf 9372063008604333998182) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273498697) (lf 828753600833699860) (lf 57731273498697) (lf 57731273498697)) (lf 1035933474257109003))) (node (node (node (lf 9740205143287027277830) (lf 837753100688637976) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 1116994970223198266) (lf 1368103) (lf 1368103)) (node (lf 42336164282380) (lf 1103512760656707606) (lf 42336164282380) (lf 42336164282380)) (lf 66528440295513)) (node (node (lf 1319057) (lf 837755297430192156) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 1117012562409111624) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 1130511270421233712) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 48929945329673) (lf 981879282807144492) (lf 48929945329673) (lf 48929945329673)) (node (lf 101167016493206) (lf 9150666041026793046100) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510280736) (lf 101164197281800) (lf 6510280736) (lf 6510280736)) (lf 3252619)) (node (node (lf 1319071) (lf 116554675683380) (lf 1319071) (lf 1319071)) (node (lf 8338874188302428700867) (lf 1130496974085505032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 828753601236353050) (lf 16175177933) (lf 16175177933)) (lf 116555346771979)))) (node (node (node (node (lf 1106053) (lf 1035953265466703883) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 1117018059967332404) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026932878448541828) (lf 1103472078054785036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735727) (lf 909815092638990368) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 954846690329395224) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589961) (lf 981890278326222912) (lf 12416589961) (lf 12416589961)) (node (lf 1695943) (lf 1130512368859136032) (lf 1695943) (lf 1695943)) (lf 2007261)) (node (node (lf 29139004497941) (lf 9150503880653881835548) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 1117024657037197384) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900403601361141784) (lf 1103490773510832196) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227941)) (node (node (lf 50031738740763) (lf 9371927868729675431980) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953542831) (lf 1035953265466703968) (lf 12953542831) (lf 12953542831)) (node (lf 1099008066820260036) (lf 7305577262904345001996) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116978477548142599))) (node (node (node (lf 1409392645) (lf 8486204919017992585240) (lf 1409392645) (lf 1409392645)) (node (lf 3422855203) (lf 918836583665827898) (lf 3422855203) (lf 3422855203)) (node (lf 57729259987013) (lf 1103472078591655956) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248952497) (lf 101166210678822) (lf 17248952497) (lf 17248952497))) (node (node (lf 647215) (lf 8486529178191163850776) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 9371981922920320254016) (lf 102816082665643) (lf 102816082665643)) (node (lf 16107798672) (lf 1130525563267301412) (lf 16107798672) (lf 16107798672)) (lf 17249018049)) (node (node (lf 117108525670533) (lf 8486529180390187106332) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460881) (lf 9150621000632472748108) (lf 12953460881) (lf 12953460881)) (node (lf 9224362949183415074970) (lf 134705073340504) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195205)) (node (node (lf 1286173) (lf 102259413696564) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9371981942711529554020) (lf 1581121) (lf 1581121)) (node (lf 4353927054535982366758) (lf 7305676342096147333132) (lf 4353927054535982366758) (lf 4353927054535982366758)) (lf 136347495333895))) (node (node (node (lf 188423) (lf 83569326587928) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 1026922976333529146) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410416455883) (lf 1103473178237517846) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 1071965575314260038) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 774704904257503260) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 981901273039798344) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1130500274902138922) (lf 46734814781461) (lf 46734814781461)) (lf 3260681)) (node (node (lf 1253527) (lf 1116987273641361452) (lf 1253527) (lf 1253527)) (node (lf 3557179428) (lf 8486529211176512684116) (lf 3557179428) (lf 3557179428)) (node (lf 12913288357382577569822) (lf 675614717875765256) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162463)) (node (node (lf 990879889489084556) (lf 125351037042740) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 9372063014101892137072) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 891794095985967124) (lf 66528037642341) (lf 66528037642341)) (lf 1144019866924613643))) (node (node (node (lf 106507) (lf 864774697781821464) (lf 106507) (lf 106507)) (node (lf 1324114368627269638) (lf 918839882200711232) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15906480331) (lf 1130494776270176282) (lf 15906480331) (lf 15906480331)) (lf 8121024600)) (node (node (lf 1812111379) (lf 9150422815860589019164) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 7114326088) (lf 7449468967) (lf 7449468967)) (node (lf 14899888326) (lf 138000521166896) (lf 14899888326) (lf 14899888326)) (lf 3277077)) (node (node (lf 101715094462613) (lf 94565114118188) (lf 101715094462613) (lf 101715094462613)) (node (lf 2039993) (lf 119853881753690) (lf 2039993) (lf 2039993)) (node (lf 7181492323) (lf 882780299661443080) (lf 7181492323) (lf 7181492323)) (lf 774702707851493400)) (node (node (lf 14966579355) (lf 1080980466318344244) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 138001058430984) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 828752502127362080) (lf 15906480301) (lf 15906480301)) (lf 1144030862041055243)))) (node (node (node (node (lf 1204359) (lf 1117019159478976523) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 1117019159478976564) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 1103478675124649996) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 7231889378995314442276) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 918828892453732493) (lf 9150539907251877609496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166211170440) (lf 9150566950839874437184) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972619) (lf 134700912672800) (lf 14966972619) (lf 14966972619)) (lf 69826975227999)) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 8486457149184428113996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 134703328591940) (lf 51683154083914) (lf 51683154083914)) (lf 3260711)) (node (node (lf 102815008792731) (lf 1144008871808598060) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581215) (lf 1144039658134208608) (lf 1581215) (lf 1581215)) (node (lf 1099008066820014244) (lf 666609717644263436) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94561490010119))) (node (node (node (lf 4630814725) (lf 774702703623634968) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 1026922976333332538) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 134702523645972) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 101166479114282) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 9371972893730832941080) (lf 1433745) (lf 1433745)) (node (lf 102266259734699) (lf 9150666030031676768320) (lf 102266259734699) (lf 102266259734699)) (node (lf 5704933395) (lf 1130500274633703462) (lf 5704933395) (lf 5704933395)) (lf 3187075)) (node (node (lf 954846693886673028) (lf 1035913683316555804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8855301943827497320592) (lf 9372062994310682837068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853149) (lf 138003608305758) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 18143888187405) (lf 105557948629044) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 9150666049822886068324) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 828744804740546580) (lf 131407143297191) (lf 131407143297191)) (lf 1035930175722176523))) (node (node (node (lf 1237127) (lf 1080947480969248792) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 1116994970223116346) (lf 11611185315) (lf 11611185315)) (node (lf 113263389532354) (lf 138001058545686) (lf 113263389532354) (lf 113263389532354)) (node (lf 2040053) (lf 891820485338775620) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 918820090991247388) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 116555346772040) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734747664404) (lf 1130514568553513002) (lf 46734747664404) (lf 46734747664404)) (lf 3195149)) (node (node (lf 18143619768341) (lf 8486340038001930223660) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416606359) (lf 9371972926716181774420) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612367) (lf 7231844327605877866504) (lf 140202699612367) (lf 140202699612367)) (lf 3162467)) (node (node (lf 2214846491) (lf 136347495497780) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960349040712) (lf 828753600967917590) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 126450682888203))) (node (node (node (lf 1155085) (lf 981868287690866712) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 1035933474257174592) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 1130511268944838682) (lf 14832738501) (lf 14832738501)) (lf 16712106168)) (node (node (lf 10134659219) (lf 8412580074508629049372) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1035953265466703944) (lf 16040468655) (lf 16040468655)) (node (lf 122059885166742) (lf 1130534360165761072) (lf 122059885166742) (lf 122059885166742)) (lf 3227927)) (node (node (lf 88520954912905) (lf 9150503889449974857772) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184537) (lf 9150612001129799385178) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789603) (lf 909801897425715208) (lf 15369789603) (lf 15369789603)) (lf 1035911484024225803)) (node (node (lf 1318945) (lf 1035947767908483124) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1130514566271811592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574823) (lf 792721502327144480) (lf 69826572574823) (lf 69826572574823)) (lf 1035947767908483083))))))
set_option maxRecDepth 524288 in
private def p32193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c67f8f55181a036c02a8f19194a0b6c67382ed058a1a1c34186550da21cb40338173063600c41db8c4f076a06047a0c30706dd3cc661880af05be33fc7aa8c0d01b6015478c8ca505b6339c17683310d0e1a0c79883b5044a0c1c0e78cd3189e34ec01887190d7e1b440338d1502c20d8c6384f319e323cc279ac1cb1e7905ce02a815d02e6019c0188c4e9e333c647aa8c0c9e333d041838cd3186202bc16f8cff05b6339c11c82ed1e6a3c627aac2951a293d4e18d8eb104e13d3e3b887189e8307fc61880af05be1a243438683076a3cbe1b883ce986330c40578f4d1e86329406a80770d163d3c67382e71e5e07f40fc81f51a8231c46448f4102ca3d4a7a0c0571e163c5c7a080b905e60a146694f2f815e3d3417e86870d063cba7a9c29318193cbe79783b49ea31dcc3834f4f986202bc7a68f43194a035478b82fd00ee0b1434386850d060b5c1618cbb004a00a401c8d21191206ec04186dd0d7e1c147a783b5019607f40fc84651a8231c469a80fd0a36066a7a7c0af1e5e3d36345868705ca0ba47a5c3031e910cc6057868b0d0e1a0c05e80bf076a0cc407282e505d23d2611e82c29e8f1dc439f4f458ee61b9a7a1c1ef0d0e1a0c17e83c7076902be0578d149e8303f402b8f369e4f3c9c3764f078d121a1c3418f069e7f1a1c34183b5019e0edc243821301721d343864f3d8d0e1a140d84f298caa017c030836e815f3c6c6738f29084632940578cff06c60d846388cd300ae08e41798291052e09c465d8c0d0e3200cc06c81651e671afc368806688471a1c34181ef07860ed2057cf1b19ce02bc1638cbb059230c402582ed1e521a1c3428ca51e2e0a546068423036e026405e81b106c60d846448c7119a603f411c8f328847015406e8f1705da01ec21181fd03f207d46a08c7119123c2c0b28f3b81fa3ce605c8f378dd21b1c37f814888470bb403d86870d060ed41b18361076e31c466981650472108a690c1f51df5108e06e8f1700b2084c38687110d7e1b1c37287190daa02e4139806f00ce168421180351a5e3a3c6904f29817e3c6c67380af05fa33fc1638cbb059230c40258099060e334c11c82eb06c631c414a8c0d1e6a32940e581cf1e513cd602c82710e321afc36880db1e2e3ccc0b2800300cd3cce02c8165028e09c4795c7010ece1c7a794cc8901fa079402c8c4f052a30340b0803101b63c860a380671deb1bec3b886d08e171dcc37940af9dea1c2c79580af1e363ca4673470b8d0a02bc32980bd03fa07e40fa81ef1a8231c464480fd0e163c82798cca507863452794cf2918e13cbe1e08d149e5b11e42304f299e523bfe07980fd1dfd3cae1b88d149e53015c3438683076a0bac183814f19a61c0c11c8f2784e23c9636687209e4715d42f24f219a6a3adc27f4f1f8e4202e436686ec9e3b1a1c3428f149e371a1c18182be815f02bc78d8c88815f3c5c65281dd015602943438685036207240db81cb189e30c401b80830dbe1b0c3978f17194a077405980a50d0e1a0c05783b5076e0f1c18d8cfe9e2f0774343868503be078478b4d3b847209c2057c1dd016602bc3438685060e0c0c6698ce7047209c438f86cb0e023c6c64481b501e6041c0808c71189e052c0b18d3a9e37079478ccef518e13c5e6388c891e2b041c0da4f1386363c4605c8f0f8e5a1d363b886e48e1732246528f0f1e1601e434686850a3623540cd81d703aa1c2c024809d0d96119c3a6844f07aa120c6904f0f836e06e40dd8c4f18623c3602480989e171a14247848b1a5e3adc69a4f098d1219241bb867a9e0f02fc0748f05879e0ed2781c6650d453c0632882810b853bfe77d8c889dfb19a43514efb8d0e1a140da4ef98cca19ca77bc3611a293bd61b18d149de7194c27d4ef18d0e1a0c18586231ddf032c1da4eed8d161a24341839d067218e4775c49b0c4519f6331867c848b0914123865c9d8b15147624ee984460cdc1e74ee780e6063a772c2090ad53b8e0ab836e9dc3199c2ea86709dbf06540e04edd8cca1a9276dc30d077119e632f86b50cf13b6632f83790cfd3b5e11f802a9dab12ec2904ed3841e0eea768c6630982150c09984e89d9f08341dd437d8d6e197c1be867c9d9b197c33c4ecb9d921972194c33d0652033a764c025004e1612763c30505793b16110808d03ad3b0e328864b1cf912de18082bc895b12b406084b69d831abc33d4ebf8032009c20a4ebd872608f475dc30305793ae608181389d230f947484eb7893a0f942324eb581fe04e2759c31d1d631c643b8872c87271a1c1c94eaf8d061acc34d4ead8182032c113417f80ba039c0bf80749d571d14754c7670e013a9e063802a847f08fc120865c9d4b127c2324ea381ce07b40bc82249d43129c0674e9f8cae13e2340c6b70d013a762a6856c9d37039c0f68179044d1d5e28c86831d123012117c7710ead08a611780bd04513a6632f867c9d2f126425a4e95819208aa749c6830d0e29c2748c49d08b930165ff851b18093a061ef8e809d1f125c746c06307ba10ca745c49709693a260f88e8789321592742c05d092e10ca741c05d01d601d2740c473092a117273fc6530c9a39f62a2869a9cf7113428f4e79889a17a273bc65b06ea39d6140836e9ce71134292410d821a06ba738c4c5098e00aa737c6751cdb18fc1ab4e6b862a18ba734c315059d) (ReplayFast.packedGroup 6 0x30f63428f2c8d97264c06880a5063605cc0048cbf05ee016462e8f3b1ece335c11c8cef17e603646498f3518f609c407e871f0d961c040a3815d02c233ac61e83c319fb073c1124cef801205cc18d8f3b1ece264c0688ceb008232fc66b868b0ca2192414a85c319fa32bc2cc82e30b4e33bc04e4f658556299a677c48308f233bc67985890bc62ec279dcc5d13260344051831b02e633dc0048cbf05ee194406480cb03ea07bc63d8c9301fa03645f98f61052a170c67e85a71e753d8632a836e9e77010402c868b0d0e32bc11982730e361c8436186cd0d821d1c79d802907a20b0c00a82e3007e02742418cee9e771a142328e8519e633c4686c3d70859264e0b98cf7001232fc17b80590d0e264c06481dd03ea31ec03c80b90dd21b1c38e8cfd0b4e09cc11882390586335a4c9c31b001232fc0b98f651ece335c4c98f3b1ec1264e11c82f700b2309478e8c7b19ee0bdc02c86850d061c7436386e9017234340f389929ecf1a1c3418303057e0b6c1da837105353d96343807900f631ec66b8efb06063d8e01282c29ec333dc17b805901721ba4363871d00b21a1c1388d3b0462335c7afc30305853cee6868f3b1d473cd46494d0d83be078463d8f1d18b9309613985a719f90c6e0048cbf1e9a3c6c66b8239184205cc67b82f700b209c438e86c70dd20c6c03b81dd03de02e406a8c92863732fc7a68f1b19ae08e417b805904e21c7c36587010e3a1b1c374871b0d861d2c610807719ee1a143418653063602e406a8c931d12309427c4cf78d0a12342488cf31d6e33c2612cf1d18f6017c7a68f1b19ae308403b86850d063a240778cf9092602e40698bf3136630941ce80ce984b3c743468ea303b205fe021817e9367124c24a849719e633c42f183d70a36115218dc6850d060c6c78e8c7b03ce077c4c9ccf91d12324a18dc1dd197e016462e8f3b1df603cc0808c3d0296058c67b400982e61a1c341830713263d7c00481dd076a0dc41b68ceb0d120f3c1db81dd014a0bd403d80610d0a1a0c61282c906361cb439786bf0d861c9436f8e8901de3d5c0678f3d039212540db8083000a00dc15985e3188d269634189a5136626aa004c1731ebe264c7a68f1b060e018434386831a1a07bc21183b506da33ac61283b70012121c07780ce9367180c4d94d0d860e1a24343868306c20f3c1da836d03fa33ac17a807b184a0b2406b8d0d18be124c02b80b90dca1afc396831d0c4e3442004c07b0592035c0044f5f93263d3478d8d149ebb03cc07e8d2118f13d6e0338003028d3d66041831b1e6f1b7c658c7730e5d2ff624a80ce9327264c1438993060e0cc40b98bfd03ba07f40fc81f503de0a2462f8ceb1ea632c2560c76f0dfd2ace3418ac11572180c5594d098d161a2431c4cb197ee015c17880db192a31f4684816501fa3cda5fec30719a6264c198806102e61a243438683076a033c1db83cf06da3cd465882c50d0a1a0c5fe8e891eaf3d5c64281e918a13d5e0f281e718d12ff65fe8cea9eab001c2134bfd9ea6121c004849701b61a2c344868505120a045f18bfd0c72302424a87570c4e16945c2400985e21a1418d8f130e5a002402b805b0d7e316c63187251d6e0acc2f18c649ea701e403d8c78996308ec025868b0caa194c3288649013a3c34087826d1d4e101c2cb4993860e0cc403081730d161a2434386830caa194c171827913260ed41db836106da334c1e780cf1e6a3c340878cb119b2317c6758c7d05ea079403c84870ca6194402b8f1301b62fdc0208495092e0274753848307dd3cee63d81e518b93c5e63c81e518b532c66758f1719613c360e78f0c9e2f0b1c66c4c8b8e96114262ac7710df5264e183833102e607740fe81f903ea07bc68a807b05ea264c6578c5518ea322c65b80dd09263c9c0b28cb1051e2fa24c9c173060e0cc468a82f500f607bc0fc81fd03ba264c6498c5d19f2124c7828f1717e53c9e02b8f3a9e2f0a3c6754f0580ae00cc06c81651def019c3a6c0b90e9a1b424c9c173060e0cc468a823503de07d40fc81fd03ba032c34582e3058e0d844c94d0998be343402b84930171264e3428c5f00ae264c7968d089a2b0d8466c4cff8c4e33924c9c2f500f61a1424685e313260acc39386c30dce02e406e8c730a363272669c6890d0e1a0c05e80e11e090cc63438243058505ce77b80af82e632ec669823300b202bc162868b0d0e1a0c19880a50166077478b8ca51e8633fc1718303076a30c61db8f52866305cc65d8cd3046601646188331015e1a1c3418d1519fe0bf416c8ce700f60bcc7938f55076a0f04138871d0ede3ca437480cf090e02e27aac0af18620b6467382f300f601640fe8d411e1602e43748f318d8e1c7469d4f27815e345467f8f43194a03646068f1903f2195414b836e9e330bf4343868306560ed268ac1731976334c11980af0d161a1c18682e306060b0c0128d21191201e478c8eff01ba32942118d149e331a1c18182c300420cc42438f0b019e07f46a04eff85de016479380b882e730c405782db05be339c67f807b05da05cc0ee81fd03f207bc6a08c71194a3c2c02b80dd01721ba4363871d1dee34ec66941739e6205746188f19194a3cd46448f55181a015405782df19fe0b6c67382ed02e61afc37d87191a76334c1b68c711dfe313e0f2814682e73cc40ae8c31015e)) (q (ReplayFast.packedGroup 6 0x169c5e245ad8012065c7b045538012330c0b980090146154c64783c30d161a2432886390b86333c31383bb1565154e0b980090146065c2a98cbd0bc6316402b848d00fa0bc4345868901ba078431c8ccf0c4e16bc1638ca7052a0dd45f681651191154e62c8057091a01f4178868706060afc16182c5004a348463b81e50a3a323c06e85af0c4e333a28ec65508460dba0cbc0090aa6065a0ccccc90b66348a0cbc1970012066428e85ad199116c63b986de8b5f3c4418e45ad801205cc3428eb7198e169466745ab81ae30f460c451d82e6065c0cc86850b4e147475b8d328a3b05cc157c5b30b4e34aa0ccc1f91e3a065c0048173033231dc2d38c86833305cc0cc8197001214742f18707199613d466385af0b56178c157451d82e606642f181970b6216b44af82af855e14743528647070a3a4a157c68b0d121a1434182ae92bf065c0b981990bc61c1e34586890d0a1a0c28d82af971e17fc31c8b8a833307e478e8f53032e05cc05182f100121a1465e8c7900b216cc66e8eb709ea0abc66f8ce3091a079c28d80b90dce1ba436186c70e0e1d2c38e819904e20b1434285b319ba3adc66f848d001e004c119819b089e32ac0db8081183a0394411c04b0131066602c848d05e202e437386c30e961b9435f872d1dfe0c7400985fb08a9065e0fc8f1d02e6028c17880090d0a065c75b84f50332154c65e8ce318f2337c249880180fa0abc02c84f51ecd1b2e0f386018c0202e2157c05f01a2037406d80d719222fbc1578c1c8c031ba4363871d04ed154e3438303057e0b0c12f89b2833307e40cb84f51e3a05cc05182f1001206642a985e30c1a31dc3008cca8c1b01ec02c823906360acc38d87730e4d18060b980090146065c2a985e30d0a194428d85c31705154e03d81f909ea1a1475b8f1d00be320c6648d3103ce08e42498eff01a2037406d80d719322ffc61482af82f2080e0208074833301ec27a86851d6e3c7417882c5058e0b240cc8627062e080c6418cc91a62079c02c831b09263c7a101c685091a178c157855300b2080c4004553891a178c157807b0aa61b1c38e831b199d154e34286e90eca02e430685510aa62dda157c07b185a32dc665804b00b2039404e831b08ce120c38d8d1d0d860f54645419989ea3c741788199091a178c30487650d8e1c741578ccb08a3016418d42af8d161a2431c868510462e2c18d82038a3631da0ccc2c9058e0b1403d84f50d0a3adc1788c29199232cc69880590636012c249871b0e3a1b0c36387070dd21d9430482ab0d0a3adc78e8c8305e2039404c84f5036e34c424981e70172066406e80f719323c34623419783f23c740b980a300121a2c34486510b92338410182af032e18e446c4197858e0b1403d86cb05e21a14341862714d60c5c1558bc9170618040728c3d08a202e40cb8c8688a301ec36586e70dd21b0c363874b0e3a0c6c6638cc9194e0f5c228804b19dd23663438f6517890abe1018ce100f6002436581f91e3a05cc05182f1055e31dc11c831b0e361b0c39382b30bc630f464142af8d16338415282af05c6093c133820300121b2c32885c903f23c740b980a305e2039461e8d0911b2257c4a08f6d0ead257e3138d3291b31a1c34285e3161229945c18bc5176206543138591127e0fe404b8b328eaf33245ff831b01b63aca157c20319c201ec00486510b9207e478e80a302e61a1c34286831322257c4d189a9055e178c30280e5187a33246418197032a3bfc46c80dd01b63db43ab8c988407338403d80090d9619442e481f91e3a05cc05182f10d1a1a1c3428f4d1e76075c7b98c130592035c4c8895f13462364157819518ee31cc4cc82031dfd304e03d8c191826305418d80dd03be3c7a7b9c6850d06121c24984910aca349a7b4c683134626a42fe89a49e771a1434186531d1213da670c0090d9605cc05182f11ee63cec65e8cdd17de124406d8f69183a33847b54f758dca1dc436e4f699eea3dcc0048f3b17de33747b4843919b63de607284831eef013404e4f759ee6002479d8bef19ba3d347b48ce1887a338279dc68706060afc79d8f4c9ee707e402f86890d0e1a0c7b98303057e0b0c1da8f4d00360d8c06f807502f20f3a7b9c0090ca217240fc8f1d02e6028c345868918f203ac7b68cff0c7225027b8c0d7059a0c727b7c041013129ae343868314d617f453249418d0e1a145c28a67032a25027b6c05f0d1a3db403a817902ea07527b6c68d0082010c0ec4f6b805e1b3403582730da2004c35f873f084d30f624a8c3c99ef12342488d228d9b1c6439086bf0d9a1b443a38cf69ed3002479d86cb02e6028c1788cbd19ba2fbc24880db01ca3da40668c3d19be0f5c213873f0e8e1afc36686d10e4201ac00282729ed307e478e8c791ea6017c06784991ecf09dc671871d03ce1b1c7aac6e901713cee3438303057e0b6c1b182989a1b02e437286e90d7e1b1c368874319ef3d540354c258ede1d0a4d9c3630535264e390875b0e8d1b2e02c805b198d114e11882c2863708e413940a3801205cc65f831b1326028c06886cb03f23d9c66b89b3008208e40fc8f1d18f60bdc612871b0e421b0c36684530e8e33e424c8cf700b230f467984f519e216cc6864c2585ee016461249b386c60a82229ccf70e4e1d2c4d98c3d19e6178c28d82b308a60b14677c4670139) (ReplayFast.packedGroup 6 0x7d478e86550d06028c19c832507820dbc1408a230c3a286c55cc5ff02e5028e0fa8689014630841858f3515671afc1e7472583ea3c7432a86830d0e0c340cb830b0d7e0ed4392836e956305940b08c351e6a303a379c6f30ee61b4a4d9cc790bc6320a4d4c0bd01ce3c1a4d2cc0517c5080e1018727061a065c1858f290caa1a0c344868706de07e41da83cf05420a6c0738179008a01d24afc6510d0625062e2862291b3126c067476585da0bbc65e4757861a0a82397c4a70ac91c9e186819706161a0c38e872585023bb430e471d85023bc2101cf1b061a1a0c10181970616108c1b186bf019607740fa81fd0c4618847a9862505021a143288c59197a323c66585c500ae0bb406e8eb70b5e122c6644199891e122c0cc431781be3dba137c1011a41080e1ba831700ba1c9438e830b08463c6c35f826f017a035c06e820318290c5e392871d0616108c78d831704df0c2c177826f00b2194434186bf019607f431186210c4a07d42e28f53083e1c9c2d785ab0916338a35fc6830d0e1afa393c30b05de016434182391dfe121c31186210b421894759831a8e4b1c7418586830d0e077435f471d861a065a383cc9903c2319236fc9b318a2077c62946d583ba32440ef81e118f23c7462d46c78ee21c922d6c6851d6e16b4631802f02ca019a2d5c68519be3adc66e455386061a1c16182311dfd0f0e3b7871c855f1c44112c76f0da906666648eb7198d065e00481730d0a194405182f1032e08940cc8cc918b216ac75b80570b92331c2488f610d8e32f403d82af191e108c0668465004e348463b81e501fa2cca157c07b0922015c178868b0d12078431c8ccf0c4e169446c85ae8333065c004865506de01642a98225032e05cc05182f100121a2c344865106ea066414a86390b860abc6328bff1a66189c2d388c302ca3264211830319be23643ab42af852a1a1475b82af07863da461e8f4c8d870d0c1ab43c38d0a3adc15786c70d860bc41e1862714d60aac67243c386ea01643418bcd103a230c46c860517de337462d8ce50dbe058421f8c9118723dac0f784230786307405f8cfc8333154c1128197014600240b9868b0d12194431c85c3033232cc65c86c70c4e169c1718cab11b23da20ccc6510c921a2c2cc829d06ea1c1c0cc86c705c61c9c31385fb19ca0b1c7b44727934a0b1c1668cdd183a33942d980df00822ecc04e858908f6336a363c6870d0a1a0c18182c30052119406586bf86e20ed20ccc23300b20bc434581991a661b1c1398f690c4e1c6417186bf06061cb428e831d01ba3262383c05d0d0a3adc69986c70c4e26947a680df04051b1e16282c71e36337a361c0db01ae30f45ed4553832e05cc05180090aa6257c62c45538012028c11281730d0a19443b28eb70b921b0c34586890c72154a361c0090ca21a140b980a3044a1cbc0cb86c700ae1d9475b85c900f60bc411c8d3b0e361b0c39382b30d161a2431c8ab30e0e0c5469585b317891d9634586890ca2332431c85c30e0e34ca363c1730d0e1a0c4d486c719be332418182c30a3a0ed41188c9903ba07f40fa80dd1a62320c24980791dfd1b1e02b817305e21a143288eb70b922504066830308ca32f466e8027092216cc6908ab1103609dc78b871d0d8e1ba43b280b9063218224a0c6851d6e1a1c341865312820ed24d4c6870d0a1a0c6328c5b06060b0c1da802901961192397c19700121cba4a0c1fd09fd1cbe1b88f608b5b1a1475b846108f2309a2a9c6851992333c75b8627198e16945e2431781ba036c5f24225814600240b985530b5a08942f1872f01ba0c5c1e18940862f1cbc2a98225047205cc2f1805900fa028c178868b0d1234ec38d86c30e4e0acc18983170c722ae2397c173044a178c4d485ad0aa6123403e80a305e2002439781dd03c207945d882c912820f0c34586890ca218e42e18ab3062a2f142d38c2f1e6a321a559c68315622acc2ff8abc976308e402c82b30e4e1b0c38d8d3a92831a2c34486510c72170c3838ca08e5f08e477f4225935216b42a9805902e6123403e80a305e2250478d872f044a32440f080b90dd21b1c38e86df17de0a546728cab0b4e08cc13946df80b2078405c86e90d8e1c7437286bf0da20594033800519ca169c139422582e6028c0cb807d091a154c2d689a912821cbc36f8f1b1eba016417880090d161a2432881ef08460f0c05f8375044a2ec479a81c9183a30e41668cab052a18e42e18ce517de189c2d3816111852ec603e8f17166702e437486c70dfe053a397cf1b01a2037406d80d719222fbc60e805d030a080a36fcf1b0e5e078478b86df19211cbe02c82f119fe16ba36fcf1b03ea3bec0808c391e7a06dc02c82f10d063cd460e803701061b7436f86bf0d861c643978277063a17ec2ff89ae928326a42d6855300b205cc246807d032e028c178868b058a3d344a082e3052a33945f7862701b616bc0ee81e11e2e3cd464849419e9a26a42a98173091a01f40cb80a300121a2c34486870d0a194418182c30a3a00941188d2113663bfc06e8c730c72170c65086270b4e2e144a08bc5089a025c59a49b383c2079463949a98aa605cc246807d032e028c00486871352316c18182c30a3a00941188c531a42037462881df1dfd26a62f1895e93231c9c658831c92bf1a2c34486510c72170c63687078c4e))) (q (q (ReplayFast.packedGroup 6 0x3432381ceb71a611c061c286468d8304ec06580c90d061b0431080088ddb05945d846c18d121a2c13a86388d3f0594609445399ee34bc2448d3487b71b9405c42758276032c06481818d060a04311414f829e02e209dc1f90275053e787831e827707f40a781f503ba032402a8c5118b231a403c8275194204ec62d818118e20bdc22983d901b6034c6558c5c8303053c0fa8c5103fa31a40658687019204ec62d8c59057e328413a807903ba015434186230c4216840c083d905de0cbc62e43d99e3e09ca09dc14f03fa31a46508c5904ea07d4628807903ba032c06480550d060bcc09d8c710c4618842d082730e421d6c37680b90303036c3198c5c8277053c62c82f303fa31a465081f518a201e40ee80c900aa1a1434186870276319428d85e3171e294c34f83850a3a314c06c80b90dce1dcc3a5845507b20f6c323413b84ea07d4628807903ba032c02a86851d6e11842328c6308ce009c00e83d107be16cc63080350872109c39f87410e861dc43b9876f0e6a1b0437483ff002a02e426980f701b2034c6198c531822317c0c081cf0275114e2d38c6c84eb0324343823104720b0c62d414f84ea05140fa80c9029e1474639414f8e0609d40a280cb01921a0c28e814f05de0bcc17b8c931922329478d832f0c41053e07e81dd00aa053c38087670e3e114a381c275028a032428e8c8e8df7015441142db844a1cc2037c05500dd09d60b280d903ea077402a8c3d04ea31dc03c8c130df61c043b887670da21bac38180b905b6329c411c03300cd0b6e06c80bd00aa019c016802f1832208c04c8cbf05b61d92381c19919a509d60b280d903ea077466d8c4718f609d463a8c29199231e213ac16501b207d40ee80cb01920154341823319661c0c17b875b19121c8413a4c4783ba336c623816501b2015460986fb0ee21b4465d8c21005e019a66dc16501b20bbc6594cbb80aa05940ee8c130e021d9c38f86fb0ee21b4406c80cb01921a0c66d8cb300ce0bdc0028033197609d613a85a10c4532ee6738c291975336e0b281dd01b233261798cb2987b30f434681ff03ea075c623c05502ca07746648c130df61dc436887010ece1c7c0b280d903ba032c06480550d0632cc03382ef05e60bdc0028033188e09d461c85a10c46339a664c16501b207d40ee80c919660bbc1798c7b187231e261ec68d03fe07d40eb81b702ca077402a8c7700f203f460986ff0ede1c240cd8cdb187a332266dc51b19a707f46654ccf80aa3bda657c055195d331e06580c90d0612242468d271a8232e62df862283331a140cc445381921a1c69d827108a63242659c0550e061d6c3908271001e0014790470380aa1b643818f5a9963124c7854caf9e661b92655cc3918213286342848b091e319475b8c629917005405c8f450d811cae3ad872a988f1a1c6578f4919ad30a611e8c288e731dbc39c47498e661d2261cc68705b20afa617cf75017130a634382d70581309e157821290df1944341886e983b05846204c15844a1b82609c0fd028d303e341868703ea301617e83b4856301ec1584bed9df604040ed4bd383d6076a5e4c4970b812f163438a649763015406c81e10426051c560871095631a1434381b10d1a3bec08081db00fe2af45588c3302d6314a411c0e305be208a599cf4318f52ae610f81d494cb090c18082c2935718cc31049a38976142c26e495f8bf2170a424c6ed01711c9e62f871d957a31f235fc34306b119ee25384a509fd0cc61a1838c81470cc405186830d0e0c940cb8bb118f61c9c63b805905de19ec1da8ef1019607bc2d0862118e609dc31280dd1d6519ee19880a3176231ec39382031e9a065c1928689076e19ec7948cd3079e07bc46c467b98ee0bbc02c83250d0a1afc21180cb03ba07f4639895f190a037475b8c8300fa122c7894331814619543418687064a29941988abd03ea1afc1da836f06560ce414089ab0c3a2ae44d14649878231f2198c0a314ca0c94324868906620cac1e083391e3626ac63c871d050219ec64389a30ba226b238ec68318ee0bcc30685a10bfe1874057433181463d0c63983250c92195432886830d161a1c1da81f918a20cc41b7837505220a5c1bb8be3190e16640b288b91092232c19785d711910cc634383250d060ed40fe8c8503f231440ee8f4318e60a14146871d066231d45f1817318f23d4c24982f51e09299619286490caa1944341868b0d0e26bc197832b17a60ed40fa81f914ca0dbc1428281190e16645e485cb1779299632486510d061a2c1488377190e16645ea85d7177921be2e185c5094a1882051c6550d061a1c0518e9316660c944378abd03ea1afc1da836f06720a045368a650c3a2ae2437cb33014631f47a18c730d0e0dd414b8363178a21ba599c0a3058a1a1c78d8325176231e463e837508460d8c599886f18e62f16628816517c52ec619281f50e4a1afc67545ad847a0b021a4c10103690aa62e6867281471a0c1c4838b06920d0c1548a270b5a028c5f18c7d16670a5c14a8c7b058e31d255ec1f31e3916b602a807b0d061a1c19280a3157a0ed406581dd03f207f40f78c51190a31cc06c8165028e1bec38087710ece1b4437580b9091e122c2d68c82957b0dc463e40a3864a1a3434286830d0e07d413781b10e4a1afc1da80a300fe076c7a18cea864b0c2c17e81968147) (ReplayFast.packedGroup 6 0x3cf43748009079e08840c046e98d0a1a1c33d813b036a03cc79e81b70d060ed41db8f430e420bd40cc81728cf71a1c09d8683076a05243968c7905da31ec38186530cf5053e229813b0d061a1c1838361076a018402a86850d121c6479e81b504de03cc38e83cf0442033c24386e9017201ec03e814e8dd30d8402a86e90ede1bfc3938c1d028d1c9e1b081490e4d1c763428687027606d40798f3d036e09bc341830706da0ed41db8bc500c201547a1842315621c84060848700f63cfc05c8c35006232ba38cc4530e1b0d840a48c7c88a719542298553157a1d0c324cc0f07820dba2a9c0db01b205245998c7288a704ec34286550d061a1c2a982eb076a0edc3248abd1e7a06d428e836f036e009407983c10586114c39046498d0e04ec34182eb076a052463b82ef0c9231ea2a9c5ab032e1c3424386850d0e154c09d81b5003e3cf4137830b1002033a386c553064a1b963428687027606d407980251e7a06dc55e80550d060ed428e82c3076e2ac4390807b01721b9437487710ede1c3437f8213028e314a2a9c5ab029231ec6418c770aa6122c2468ab31909154e0a48c8300fa015405c85530dd23cc463c45ab829204ec32a86830d0e0bf41da83c10e3a0dba18dc6851d6e052409d80550942115462c802707be3bec63f8c7b190231dc63c80350872036c03586d10ee21c642d5831a90031a34077876581ca076a3a1c13b01b2036c7518a5288471a34342868708451cb60a488228e43316c3768c908b5716a464344239e7a06d400f8101019e038c07681da85f73d1c3684199893626aa0a7c14902761a143438c8319be3d8c0da41498276052406880d901b6053c649819703030c2c24d842314d5053e0a480d91929052617d81970292121c17d813b0d061a1c2fc830b076a188c31083b70c4a053c3908281016e2acc0c085ab0332332a2d5c05517610606679848b19f1053e18585f90276053c3908cdf09162acc671414f890e30ca0a4c2fb032e1a0c185849b0c460a04341830b05f604ec343814903020bb42d5849b0c4218941da83b70bf201e402a8ab31996079c0a745ab82920604176813b0d061a1c18fc30b076a0edc02a8d3b0e321dc4396831f0c4a126c31041818616126c0c0814902760bec185849b0b561a0c31185a10e42337c2fc8079032601543288cbd156617143b2860110023d5a365c0e5013d0266072809882930bec0a481968b570c0c2d5414985f601e409d80550d0617e424d830b0b56188c66b85a10e86052465f8ab305e61b2c67c47438616126c34186230ca2107c2e2836119d51a7e342868317262e2c3018b84815f314405744538eca0bcc65f42fb8276114c03082fb0d3e121c61c469f88a61a7c7a18c648d3f114c17d8bc500c229c47a1836d0e8601e402a8c1918c20bd405c86e90ede1bfc24b869e98c3126c24b8d2e9833125c66e4a7188a6107c6304743827630e2381c7430c411a7e631869f192d114e09d86550d061a1c17e83b507820dbc5388c9905fa05cc658848d0e06114c27a8d3094e3306434382fd02761a0c5384c199e86306424c8ca098331a1c17e813b0d060ed41e08c19092e341264ac13b0d060bf434383b507823d0c64a4c19893605cc34382fd02761a0c1da83c1198601e402a82f7183132860f381df1939326624389aa991f1d043a5c7730e9531d617c80ce866b0cd40674c7181da089a636c04d01352ace0b98683061604ec34383b50d0a1a247448ab293571a0c4d54c6583260db436f4c618ca60db427d4c5f85fa1c0a62cc68508c929c61da83c101e229ae79480ce94cf1894341868714e217fc3438a6b14cd314617882f7197d311e03082fb019d25063288683128130f6184872092830bfc4a04c3981e2033a619c3050b5526ae17f89aa98430be461c47038d0a1254078870308c924fe2fe85ff14d6065449f4c198b661802609c49508c9304601780868e7f036406d873f19311c86250868508ca008c34187210c411c7e06d84890e3d2ec618f8eb11a75294e06d80d3184126ce06d848f0b521c7a3a1c32907823ca239fcf4319e516ae34382c3004216aa390c6850d8211822d5c68b0d0e0afc16180cf047a16aa381c023019d1b9e1b685c48d8312ac06745ab81ca0ba222ac687060a0b0c01486850942119213ac3050585052634186210e4218cc678413b827607c40f6865309f104ee0a480d902760d8464a4149827607d406580c90d0a1d0c0a48c811d6e1c844d9414983de07f409d8bc5029209d40b982f51a29052613a813b0d821d0c381836103f205cc0fa813b178a3d4c0ee805501721b9c3b9874b0b561a1439f8a531d6e052400880fd08aa31920a4cc9503ea04ec5e28f5303ba015405c86e90ede1bfc0a44a538e86341239fc13b178a3362377c6ef017116ae0f781fd0e861b040fa813b178a3d4c0ee80550b561c0c0fc827502e60bd405c86e90ede1bfc39f8c690d3e327239fc13b178a1d0c2d581f503f209d40b982f50d821c0c7a981dd0d0a146c5298eb719321cfc6324a538e8607d409d8bc51ea6077464b8c630e7f0594793470381960324342873f1962349c66387028b5716ac28d8ce28e8707f40fc87428293317c02a8165029126ce09d8bc503ea208e05189b3191111562f184548e87107c32984fe8e7f1a0c4d547218d0632e238fc43f00aa)) (q (ReplayFast.packedGroup 6 0x4325ffc0c1017e18823afc65d047e1d7a3b6c2c7046a1db25fbc5850cb92fce2a1869a97df0bf419f4be987d20f9c32e4be587c610521e6c3cd0d352f8e24b843297c3130427346158c2a1ab25edc4bb0a3d2ec660a8084972718cc19f4b8f8c6e18d434d4b8b81a600bc0334b89819a12ba5c1c5ef0d352cce2a0869a957b0ed4559c34b07250e661cc80ce95630bf40fe8422936707f44d94717846a0acc38b825c94e3014c20a4a6d83f2017c1e04a6b842a02142d8870e94cf0da432e4a5385de169c313860893670c2c75049ab8dea1b824d2c343070d26462a084e89297051c75486c8928f125c2574941878a1a6a49fc3dd082921be014841690471b0c091480185de169c3138eb304e51dce26c81248ee308fc136476f861605223b6c2ed13220aca38ccc550e311dae1ee84168ed30f7420c47679582051a3b1c0ef044d0f8e1f183e10cb91c5e38b87288ec303bc257475f84da1d762be802a8eb712ec1fb84da8eab059438c43c3878609c23a9c0771eb10c6e03b831a87b301641ec471f80fa1c7a3a7c2ef13651b3602d86cc830307bc0c046f783c21bda28ec0630a391d0e0f08cda8e7f01dc608406b80aa01aa033c05500cd01b602a806c80d30154034427180b209c2043c077010d022603b8088856701ec159419b80f2066a214c05b0851109e02d8426810701dc041442580b61092216c05b085910ae02d842a84ef016413b414b80ae052a0a6c0570299051e02b8146889f01f4227408580ee021215ac07b05691b163b786c48e7b1dbc3a947178ede1c5a37ac76f0de919ae3b8866a8af31dc42bc43db8ee20f6a35ec7710d791cce399876a8e6f1ccc3b1472d8e661d72393c7330e791c963ad87688e431d6c3b0471d8ece1d52389c7670e251c563b987368d9f1dcc38a466b8eda19aa2bcc75f0af1005636780148d931b2400a46c58d8a005235ec6bd0029053e06c8055029d1c6607e8057189d1c3632f8ec08e0f013c75c46818cbe1a02381c0eb1d151bfe0778e968b3319842cc46ad8d061ab2274c66309d114ce34285328a6b1a1429a45378d0a14da298c6850a6110ce031843280eb017403a45978cc2165a2cfc6610b3d166e330859a8b3b19842ce44ef8cc613ba275c66309d5139e33184e689db198c276467f8cbe19fa29cc6850a71028e22480a28013002460146e580122ffa36ec00917e51b560048bee8d3f00245f2464980122f6a306c00918110f0618588d8833317cc34d417382e208520a7cc2700cd03ce2fb82e2815f15942648536814719540518abd0c91028e17e86550d061a1c1e0836f03f20ed4051832b1e35028e36e868705fa1a0c32a83c106de07e41da8f430d1a194436a81d70332028c05784f5029e17240b983390d0a1a0c34f80f30d0606544a5893f128d03ce34380f2815f028c34382fd0d0607e41da82fd0d0a19443418339052602bc2e181730c1a146c34fcb8f0d3e17fc5c1460d9996338c6168cb71a7e0bcc16585a70c191b56074865506de1b540fc8f188dab3db47b741998caa0f041b781f91e520bf421186d50332208a36fc7330e9d1b5634382fd0d0619541e0836f03f20ed434286510daa0ce405785c302e61a7c2fe86e48dab146c0cc86d48dbb1bb41e0c2970dba1a1c17e868307820ed40fe830d00121a144d283b915351b7637f868705fa1a0c1e083b503fa3d0c1b186df00fa1c0c6148c211e360b1414b800917c62f944d28be917b603f401c81bb01aa020c0cd86dd0e0b1dc43824703852e00245f785e30332303237fc36300120a5c5f046f781ea057c0a346d58daa338a376c00917ed02be34180ae8dd7054408746e9808e3a0a372c5fb17111b562f18d4084e70164139467b83da07c427c46018cd21a8205cc6eb017116ae02c86008a3b03c4229c497019d108e078831f8932033a18dcc2f010d052625280ce82770c9c06740f394ce29b2057c86f0c3900263418687027602bc18d8307076a0edc1b6800902923d0c36f80f3093e108a0a4c009063604ec33d4009863e1c9418d8149001204ec18f830700c23cf43438683076a1a241b083cf0442033c253836d015e31740f48cf882930c7c18d813b0d061a1c183836d076a0edc5e28f430846052407984a702e50c7e386831b82761a143418687063e0c6c55e81b5004e1194066849f076a14741db80f286370c6c18fc31f0b56114c0cb45538ece1bda0a4c0af0292028c36a85e30e0d114e09d8abd0b561a0c34385f906160ed428e83b7156603ce3428687027606d40798f3d036e2af405784530dda07a464e445398a6078c634431f8b5602bc05280b3029204ec02a86830d0e31dc63d831f1e360c0c16182c5076a08c4618431f829202bc05280b302761a0c343872d063e31e20a7c4a7128102be09d814f08a602bc2a9867b987a00222a9c14f08a602bc09d86830d0e0c1c1b683b5076e2f143428f430aa63cf40da871d084606dc07984a10e420bd40b94553829e114c38680ae88a704ec2a98c5f0e8502be0a7813b0d0a1a1c2d58453036a009c23280cd090e128405786e488a7053c18dc5ab029231dc63d82ef0636065a0a7c149014604ec34286830d0e114c5e28307076a0edc1b6814f0e7e154c79e81b50e8606dc0798f4303321c842f18172829f114c09d86830d0e0c1c1b68361076a2f14344814f0cf6) (q (ReplayFast.packedGroup 6 0x33fa1edc0db05de0f6c62786d10006019a6bac43b088235d26bccd791cba111c72f4d798886399a6bbc439087e10f47314d6984b20d72228c2f308a1323e6be84351af120264048d7a8dcb018c02f8ef28147028c37240239f2239947d68681102201743f685071f72008c404cd77086e360a011cfad0d0220443f6850700ba3ee46c08e650046005c20a846700ba031c05d84b508e635fc030805d1ad2360c64785a910113ee67d6868110221fb42838e65087e19da733c4451ccd3ede2a08be09ccb3eb434088111f221fb428386811022018c7338e650baa20227dac63f06b13ece2a084ee9f5b1a047d685689f6315ec2cc4faf8cae13ea7c6c1e11965399606380bb00c6399425a8f831f193eb628685011f221fc27d5c6b91eb1323e1eb8489018e030c2d08f830aca1464647842c9f5318c434d4fa78a8232aa77bc02f1ded3e965c782a0935706fc4d54cc9898215046644fa38cca1a82647cc8f089d3e861eb844e9f3f12ec26d4c298cb613fa4d5c08513560492002c013000a30a27cec5ed0b2d3e6e20087150da53e6619983ce9f2f1b447a384249f2b17d434d4f938236138216dc2db06393e3606380c300c6017c7c64f9180c6017c7c7c4c109f53e362b284c909f51a067c38377018a030c030805f06de1a041a583b49f1717c431c4f898a7e069c0ea4f8786ee1c323e3c7db0ef6083c3e34f8581ea313a7c1c06300c2183c2e34f818a7e1a6a7bfc5f50b3d3df62bd85c49deb3bd40a646cd8d9a09ca7bdc3d3086a10927bac2331ee70bdc1394f6f8a86139a7b6c04101be01d27b5c4a50865185635886149ed303dc0de819a9ecf132c1f6865c9ecb14f422b8c0c9ec707fc1dd4f61840e0eea7aec19307113d6e7ad8f5d106a046c48e4f5d822e047c44c4f5b90b2239408c89f09eb31a1c34d4f578c1e1ab27a9c6670ce13d26260865c9e8b0fec7a1c5750b153cfe31e84dc9e7b0fe42ed858a9e77163431d86729e7307bc6774f358a3e19042f2461d86161872799c6650ce1135e32084d70b1d3cc62bd85969e53173c793c5730b153c8604084709e3f17f4791451f8a9a147a78ec5fb0aee179278cc5f7012e0b9278bc04d01413c4e7138e310bc638e2788c5490ad936d61668db48d6f1adc33e4f0f8cae13fa6e4c3fd0b1537162f6869a837737246e281bb1b253c3634c82e4909304440ec460b891a182c39288489e17371c0dd8d8a9e0f15d42c64f058a0631f277fc44d0bc93bee25d850502361372776c4c30a6d337e3578cde9d8300bc616c48918593ae62bd865c9d6715dc758c2ab0bcd3a8e25d854d1cf53a862a685209d27132429b4e8b89761372744c6031df9350615583869a7f197412583929a7701ec17688489a6b03c42594d3380fa122c1ed4d3181c60b6404e4d2f83ea0e440d64d2b81da339a693c0ed1a4707c40674d21808a01d268ec5db0bae2c2a68ac5d10baa17345814cff80be33fa686c5750b1d342632b85c49a0b0c541dc46df9b3605a46c240158dbe005267fc06309f933f625286ac99f30b1c1584cf7809e04fa679c4bb1cf533c660a80828ee700f43b94cef8606033a379c44309b21bcc03440fd81ea03f46c346f38de60492675c10b0369339e0f780ce989f015c79c482180a600aa40fc5810cb920761768235058e0aca40dc4910b4a109a405cf3706391ffe24e8ce68fbf18ec35047cf8a8a025c0ed47bf8ae616323c8c32b079d050e08081ac827b050c00c813c8eff17f4351437f90161dfc3c8807900ee0dfc0e1477f901601f403c87bf10421dfc29187fe8eff14fc34287bf104201f403d881b0efe329440e477f8fbe207c32f86b5189e1a6a1bfc7df103e314c10487cf0efe1adc1bf8e9899cf0f942194ce58d6a1a6a20ec25905a5104e209801d0839338e072809c99c3013423d83df0829337e1c08e9899bb15342b54cdb8a76130c2744cd7898613b2669c07700f6317a665c1a703b1332620584ec8fbf1f7c3df88210cca202c663c50d0ce932fe0ab84fe997b1ae419c8638997713042754cb98a0619d265bc50b0ce932c61ba8190995f195c2cc859700a60f8420a4cab898213a2653c40b0b3932962fe85e8992b14fc64a4ca18a06321a64ec3f109cd32660ab84f8992f144433a4c95834e14ca124c24904961972649c57f0055148e2a68522992301e403e8c38990f199433a4c858d720ce41e74c7f86060ed263ec4dd0c7a19d263dc20f0add31ce31d858a8fd304dc276475d8afe1d723dfc7e90d5e207c40587bf0a1a1f7a3dfc7e90d5e207c63983ab0f7d31ce03c807b071a18fc33a4c69898614c2632c1a718c71324299433586460cd2630c13309d1317e18a82d098bb047c0e248178616187a3f4c80b103601e403e807b0fd217ac320852518ba1ffc3e7853f18bd1fa640d87e90d06316440b86610d35317e629879098bb01e403d838b07361efa3f4cc5b0fd217cc40d8c59102d316e03e807708d9316603e807b1879314e03c807718a308340e14c4f80fa01ec2f68817103630f62ba85ea987312ec2924c3580b21d1c6128f251eaa002c1394c338a7a14da618c0ef045530be2d88740985b0f5c21f8c29884e309e17d806a983b07c4077831e983306fc0414c11806a036c222806a981f010404d4c0d8ab230262648530980707cc08381ac8a5717dc242410d8a56) (ReplayFast.packedGroup 6 0xe9c1d482f508ce047418d87b10d810ef62ed8f428637083462882c9077904763d0879f12b2254c06786051dba314480980d10aa2047418d50eb9432285c6508a04a1d341a480850e3a1c63c8a873c4d91a19403e29f900ea01b1a4c80650618d721ad4806899d20c225a2872c5770c061792871c5f919794386326869aa1bf069c7ac864d0a65437649e8ca11255436e61888e8a04b409415e50d981020b4a237c08108dd435e025809aa1ab0cbc17150d3861a0b8a7a9c5cd1ea543461978d2ea19f08341c9819318a20ef403f830d05c943361fe90cb823e3eea864cc87144d431e33a863d0cca19dc73784db0b1224f2862c3ed0b0940de81b859c9e0b047c78250c3849e0d5a631cc632025430606f82e898c7064c63150bf89a206ac29950bd80fe0ba2154c665055142ee85984c909ed3eee7dd84de8a5f132429790b9a16613da85bc5db1e6542d6343834b103d42ce1f2849d08bd3e6647f83fb11f134be13382e28a5f34bc29e900d0a5e3e6469784570a7a40340d481ab08b20cd417182e5012a097c01544658a8211cc24a84e7098a130c23250b18d061972857c495096942b61068207115542ae26084f6a153068c0ec509b8a82426a853c5d70bb6277280bc02b0272405a814d02911fd42968518af30a2622aa851c50d0a22220a850c0ff09f1427e2eb85d916251fa62a0840d0fd142760808138a137102c273509980461f923f0c0230fc1425e0fa83b4a12b044435f509383260cc2848c027003a04fa847cf53144134be6979088a11b140c33b4cb78cca32da845c4cb0055422675b84f70996304a843c2a51879268e08d89a2a10b04441ac5083865e0ba210bc0ef042e033a840c21d027d41fe0cf81d6a0fb03bc0eb507b8d661ab283bc11f0d7d1286250830520ed41a61f69068a04b0be48125079849608f42cc5077858600a423250758a06141c57b50738a06141c57c50718bfe3c0a837c1f3020e06ba836c64509b941ae07784b4a0d30f7c2cb50678bae18aa832c15709f9418e7da8672a0c3064c809505f8976412282ec20d038d416e32b84f68ae715cc2e5858aa0b30834280856ea0570cac81542d785420b5c14f50578bfa180c5855055823e046c41d5053899a1972828c4cd02b213fa825cba90a9a2e32672c65f19c934be697845908ae14f404b8c3120a207640eb853309a2414c174823d009e412a829d05305f203b41618c750036085c09f50519862115c22c81a50342025c82882e920a60cb463a5053804203141615051847a09948254d2f8a7a34bc631504f847a1672826c32b05d13f967f28b10a0970b0c062802aa093047c26e504784d61672822c64306b1410e4a6811f16dd41062ff8efca07f093c1ae503d823e0d6281dc5f90c7140e62ea8b96a06f15c42f55035823e0d72819c2670b3d40c648885d7121d40be2808503160940b61fd8d0ca057099c1745029841221e2813c11f09c11f6601187d8a04317647a25013841a0702697d013204234ba415c20f105540961828638a047047c1068dcaa04302fc05e82c3004a06b2697c4571a5d407e0f5822aa02711e4297845708b206ac15c8f99202600ac078826505d1407619682e8a0270adc0d480ce9a5f0c0c69781f5003e033a802cc0309f1400626e8fbb8c8a0d627ccc05f00c613fa7a4c5010a06277a79ac5110ced1d4e06b87529e5317347e74e6381ba3eea6bcc4c9193135de1fc8f2882e703640b9408781ee398a01cc039010d34ae6bb8d789a3b17f479a4c898cc63d22641c5cd1a39320617e8d2a983300dc60c418181de060263cc53f202531de29d9000810b00dc0424c658d723e62618c53f18c92f160f88c308def015c37b473f81a61cfa22ac0790d0a01f46418eb7190201ec63c8bc518ee115464486512009406e342868703ea06c27abc6b11ead04360fb810ca033118422f84c3202f0f7c27650158b660012809c1a70a69404624a845ea01f069c806c5330cb60e4a805c07900f60cc2804c4a7060a033a803c5770bd540162d985c906fd400e088835ca003069c7ed4fff8bae19da7fec55b0d593fee3488ecc9ff303fc00c802708323e9c20b4ff78cb217127fac0db00093fce32d836e8d9b0f4c2144005800a1b327f8c4a703fa1aac2b24fef8992156c27b4fed8ab6318a7f5c3fd1a193fa62ec85d30bba2ed27f3cfe5161e17ec58a4fe58bfe17f45844fe389ea0dba7f0cb0f07f22ce27efcb6507fa2cda7eec5cb0bb2175c5864d15960a345457f4cf1805e33c2607cf2b0299037e06f8c0e9fb7130c2994fd983ee050a7ebc65d07c63f562c1802a896f140c3384243848612da678c0d319e2019a7e9c24905853f46367871a9f9f199c3394f738b663dca7e6c54503b53eee0df8fba9f9715042764fc98396026a7e3c4b909b53f1632684fe9a771ac4356472b85621cac69d4d099a1213ea7e1c6b10d353f0607a81469f7f11cc7408fbd99b610527ddc2cd01053ee60f481469f5b150c2774ef3862a0efa68bc4451a2d399e2698124810b06fc06a80849ccb150c6554e63806e06f40924e5f8dea1c224d5c03701aa26aa72ec5971c93195c2764d8180c601842e24087859a021a396c5ed1e611bbe377872d0aa935fe2cc8d7d80c6017c7874d6d9f4a12d26b5cd6b1ada110c7244d6b887a10d46b54d7b841a15ba011c0230a92))))) (q (q (q (ReplayFast.packedGroup 6 0x147a89fc6610d0e0d442bf865ca27b2cac89dc44d08d534762268d1ca273177433b51378a1e31ea89ac2810af6170a899c34106ad44c62f68ce49053165c414859ea25f113488f512d8a862f82895c111207d44a62e88628a24f175477c51258bba3be2891c6610be6270228fc54d0a3e18f4352452583261492890c64306ad447e2fe85e50c761a8a3d7c3150f5d21261ad82d300fe212288ec11103fe075288dc4d90ced44661bb867ea0f341e415e5117862a20ca88ac3150c59444e1a58ebaa22315ec2cd50f38d0e43cc015510f859a0d72886c3df08c52ee65dc85d70bba2c025dccbb90bb62c42885c69909cd442620591078be6165a882c54d0d49440e12c835d2203044465550ff8bde3392801c2592006336a87ec50d0ced43ee2bf8596a1f3096482750f7851a171a7ccc5830cb927364e68a0f18f6218a75dcebb0725154633185ef0a823eaa232cf9908ca154272ec1331cb943d62a0840b17c143ce1a88fd6a1e30a942f550ef82224372876c68706963222827c35b209e163a875c53b0986139c66d83df00a2105a871c57f04c2166286fc4c30a76139a86ecfb50ce92ce633286671671436e2f690e8a18f15fc1318598993b096464e8d0ca1770fc468650b7810231427cccf9908cb119408e508985021eca840c3df202141b66438e6f04b2267a827c3f1022213b27ccd0b31f320472806c053009e13b27ccc4c309ed331e66382bc99430c3465047258e4a1d1a663c57f209d324e51389af17aa25645d54a9187fa136a4e0c6871cf926260298418930b199c33a46018c0618024b2c3f70a023e7a1aac4d906aa34324acc503123b0964737482b823631f208ec11d21111e8612c8f068f1704644314551892a118208ec11d0bde42ea08ec3ab023914be2818a06823b42ec29e90bf0a5e1a1c08e85510f4220ac3c5866108b2256446b47a1a17614f43438ce5023a15446188923123a248433286730bb624122a8c5510f41256623985970cae1964134875e8f5f0efc3d782d491af167c2cc840f19251fc63328cc68f4342ec29e868719ca1e823d7c1bf06b91e8629790bb0a7a047446b89590f5e14f422b844912ca1fc44c287a116d5261629e898515222d3c7d585110c9a326444e49859312096478385db130926265a5850d15b51fc63f88b5916d63ccc2ed8ade8fe314f422b8449190e1e865ae87f10f422a4a4c2c39514f125964c2898921c625923d7c52f2176047429e88d712b2115c3d789c11f56193429981a9072e1b024acc9591f3240345a78b6b0a2235e444e500d9f3240348368b5d04b23c1c686844115c541b6332867320da14442868d7910f941b65a590618bb62b62806c98b130614344b64f99990e35ec5a9495993de27e4106856f125f14344e848d793f62db44c68b5f16aa09647838d0d11ae2dcc32f8fab15ca2a542208d7a91af176c5724833841a0efa415c53d217e115c0d3900f0a66195c32d8ebd0b3a0c0c23d840f057a075c3f280211e7120a632c8ebc8f670d2c1b74799849e166208ec11d0aa31a1c1a58661099213dc75c87fe823b1ecc08e90bb0a7a14bc414855120c2437c41545518a7a154422489590a7a154422b883311ae09643cc865f1f563e64686479988921e6448087a18d723eac3268f230a6617e43d048d78d0e339446d48338d0e339447545518d0e154486f8ce50d722ab22a8c8ff0aa224ea414c7b3023a20a4618882b8cf22522414c7b3023a14bc224883312b21124415882904b2235c12c8d0d07f6244474c835d06f2239608d882e91af1ad468683fb122120a646d88d70d6a234c1fd850109c23a6408d8381105120ae47588e30d6a3c8c2fc86391d320c341c0882b077d20ce618867912751ece08e87b3106630c44978503218d20ce3d9811d089223944198959a10e403a419d0c70a16140c6bc883291cb30c486e47b3823a436c08e90bb08ae14bc22487b30aea17ac152879f201e23723d9c53d217e23943d981a7201e0c0c1d482bd019e006c3f2c08d03ae42040ec411da17614bc08e87e512b2403282cc2592069403608f853d201a35a482c50618d721ad455d50598d0e33944d6500d8d0e33945dd4c63a0da0d6a4acc11f1e0a31f42858d79115d1f9629790bb023a256408f84570892318c61e82a5072a1f948068d691d9a25a2806c11f20b23b344bc83fb09c214044ce47e5823e14f435a9061075209641d38d0d07f612ac3f280ce98c7047c29e8c63201a0e547668aaca01b14f408f8c630892403482cc11f06ba0d6432185eb058e0ee2806cecd1341318e35c86b5155a318c5ce49598a5e42ec08e811f12b23d161ae83590c8a18fc26f85890ce5256629790bb12b204724e2c1571ce9256608f8f0518fa142c6bc88aa823b04745138a1312b227147668a24938b27144ed4ca183fe0efa4e2c507216d256635a8a09194228923d0c1a9065218e22a8c65f1f550c6e5168603143d04ee19d813a823b047418d85510f420e5476689ca8f430e544df879f8bb63d122a8c395138d0c6e224831b0aa23c8c2fc8639061a1e7c74c8379077e083410388568f3f277c82c8a0c8aa315443cf85db13a91e7e7a289d48aa3140c6bd431b86363b3450b431b8cda43aa08ec6b90d6a04744e689cb1942271208ec6b508ae11248758c3d1e460a948068193023a283418d8956823b) (ReplayFast.packedGroup 6 0xa461884c903fa156429b8cef0fca117a049d1190126267450682591752257c68683fb15f504761bd8c8481270e544af9119075635fc08e89b512ae26b44ca9141235a25fc2fc86030a8a3d9477d89a70326212c1a583931d7a3aec049914b0752090c12587e50b9210c48b1411d869644641d5895f1afe04745ea8a25171a3bec7b2915b1195047688c83ab12be35fc8aa8e89063604745938b37109346b47b291b30bf2064c12185c304963aea08ed11912be0eac6bf9155023a064c7b28a0104b234341fd8aee823b44641d5895f1afe45548a583931d7a3aec121811c863745047f58259140104762ba8393054a179c2fc824b00363a242a287e50752458c8e2854d0d4a18fc424811d0635471608e8b86a2ab28b412c8d0d07f62c6a6bfc34b0a7e069c8aa8d7ea3831534453495fa2322d4c1d58b7323822d1c4af834b23870e448d951c1a2320eac5b981a712bf2dac1a583931d763a24152824304962d944af91a2a1cf09646b490e71cdd46fe2818e6f1f3e162433b51bd8d62183c7ab8ab10c7146ee33a863b0b1946e615291a28e570bb43954b838d622e0a8dbc3fd07f62b428a5c025229546d60c981d48fbf1f7c2f351b38a9a0e4c0c986a5236318f429051af8a0a046c80051ad8a9a1a9a8d5c11b06b9279618a89e4a3530fc42c751a78bfa468a424c2591091469684281d49f6b3ed43524d3f8d0e34fc75d40938262024c0ec51a38aea179a6bfcd7f1d7505260318148a34309641ab4eed8a86069c776519f8a020fec7cf519d87fa3d0a8cdc4f909f6128c2b2519983aa075c8cbc049027d46562878ae2a327032c25744b381de08b406584b2a323132c8584f038bfa3c0a8c4c5052311463e24f8460a31b132c32e518b8e161d028c4c20f0ad5461e04e9185809a0762063d119018d447626e911d0ad5460e18a862a9aff006c0128d7ea3030fc426d517f8d320752189c313061e02e28bec44d21c945ee1a090c2a2f3046c1ac51778bfa4452141c2830b8544fe34883ce818f031c0d3834b1d76132489f5175899219728b9c49f08bd45c61d58c871405458613d85c4a2b7064c1a591558726090c89ec3751dc53f1e285882a88031af439a84009f4717b47d84ee18a923e8a63bc5ed0b3d27fe1bd819093db199488249e5841e0efa3adc3ab16a9147e2a48f56818f0eac63b851f125e031c4f6875b06961a1c4ff89e5140127fe25d8fc71f3e13740c983f10222458475e8ebb0b3a006c34c809c93cb27944e983f71dc2136c5a489fe9f8f3d9461c89eb089a289a3adc9e713aa1d6c4fe49ed98ee27ec4f689ef105315342b4451f818e20a428f4fab8236222a28fc3ab18ee147c1a58fab1f8e0e448b08ebd1d76006c01484150b3502760ea81d901c202727e3c34b0d0e0e4c0c9913d164e2bbc8aa83f70a023f1c75c513d9eca30e459f844d17a93eae5958afb17520fdc89e451f968e2d4c5b58b23089a147c1d58b729d8b12ec7394cff8bfa18a25a0c01b00521052414c3ab10512ce6023829c9053031c63b88290bda2ce45a04b4989723ae259ccb491d8a140c33a863d0c7e199c26d835707e2093c2cd857b16720fdc5874b49990e140c283907520e62b248978ae696833eac5a08ae50bba2dc25a0cb4122b6321c2208ad89053031c67f83f116920d2c63b8687195e3ae44148ec522df140c8b5c6750c7a136a75cc6611d712d2663b8cff07e2031c5a08b25169244ec5b64b419682456e643850d158a2b5c8a08ade96832c745a0913b169d3eae77c8ae521fa2d5267fcf4919fd3b1657e8b7b1d8a141c7cf4829990e140c283850b20ea20a464c8af50a9218027b2c4bb1d413d26134859e99ff33fc2cb4ec5965a0fdc57e4cff9e9245821e4c55b1861031e1d580c6878b45ac743419f8a06141c2858880818f031c0cf8ec50a8a19842f98fab078a3d9425a43c5818e067c8b69161224617cc2cb8599080e3af48a483c50792456a0cfc5f3034e067c0d1916d1e9216642cb840704c23a9c8a6856519fd45b62a285f3003a024c2078c12a2d714142848afaa2cf2d542868ae4a2ab2e545c68e89170d3d260d1819f034e15fc2be8ea722aa453208ec4310b91031e89185f30d76047406391610b323af432d840f080e3d228b0c6590afe3aea8a9d16715153d2633086870cba0e3c8a480c3018a2af26bfc13f22a5031e89186bb023a103c20381a7033e068c0638d7f04c233fc8a64d7f8be635fc46b40c78be6159406391611d4d24be49789df141a14044fc492fa2d23d24497516993aa141c4f751678a1a29e28adc05d00c20a82743c8b31116140444f48299052140c6bec50d10f920a68ad8507112d04762f9882918ee069c0cf8e87034615142f986610d0e047424280930b2e167c32b86591afa1d7a8b2c0230ef5458e010824d0576033a8b0c26111ad456e4408ad915f6268c5734c77a25a31dc1d5915aa28701fc2384c778a86130c63b81a70a6e127c8a1515f8a2245762868850a2b744b4208840906961304876913f1d7645340cf80c722a945662bb85fb0bcd455e2ee85d3143d45562b28d7ca2a745140f781d4a2a317744ec514f944617744ed514da29200ac8a5c1a31d7544f689e8b78a2930d441a9802aa28f15fc126514583aa0764070822c9827304c2424fc38cc217b47e1514388160f7c22f5141889a)) (q (ReplayFast.packedGroup 6 0x27f61a58ee28fb727bc7cf89fc86470b9c174832305851b7615583308c931f6401185030fb5080e36e82030c910e2e1528193071545c620484c509d938ee16389a49c3b17b42cc4db59c7636d470e51698d0a280c8ba49cd834a27325f6c69b17da075a8b3c0bd232542ee7a28fd50c713c6e7ea8f448dab014c2cb42039e36080c16486d49b970aac1674dc183ea06d23bdcd4f0ef509be0eb826f03b535566aa8a3d0a0e29326aac50321752a562a2853f0bda16642cf86390afa3afc07884af082a032c0288a949a9f35546e58d4f02ca37026edc33305d1358e28188669aab057c6aa816b1bb5057e0af81611ac5421684289568567178c159516387d611728b0c05f0055456e0ad836ea2ab1ffc8b984f6a2a70c2c311514d894610ca836d06d1369452e0fe8565019a0ed28a0cea7095d449e29f84d1034a449c8b98536a24f14fc513853308be069475341a1834214ca7a2cf450c71447652886c313f143be501865ca1cf0d0c6a050bb8a1a28e2084c36f02121972844c0bf017a0ed2842c9bd05562892836cbd5055629d2743c9710a0625b2501c34d1d0d03160628a02a0c325e44ce850113153f5605f80c10c453d962648a269e8b126c2574ef1882a0f7427b4e87869e00aa734c499095d35fe7788638993b327443e851115b13276285850311010f6e02c83da968b2d148a243c5878a3a1c8ca8b5299270dbc0fc83b498f713341a7865c9743150c738802b025e13a25c0cba11702459a63cc157193213f42658432977b2eac5428a930a022a925d5d1530a0e140c53d4ba196362dcc2808bae9703141c2818afc96db0304065822c96b307bc1da4b4583e207525a1c5450a552a560da81d2944f14fc2984a0381860ed24f6c08b03ad27362688532938b056c27f499b81160b921ccc397073122762eb87a090832104283850b107d21064b685131081221e44e85070a16221a44ecadf0a2622724ccd18f08c9263e2ba8f3c92fb17342eb8a1c92bf069c29b48b984f20dba44aca290bb2277a42ac2a11a420a6a424c5cf1795201e1fe8806903326c412c8a28900f0fec569424387fa0fec56340938696024a063c54309d1024e12180c701262e64403868722962064331854307562e7c7448b97098232ac27381371fad206640c8243018e024c88c8b9d1696141c57948198486024c0639119173a0eac6438b9e8127090c88c80c701262eec40c85030a222d6476888b89033031c88c824301262eec1d58c871779092e2bb85e681270e541a583ab0126090c063824b1da2428c643881918f622fa40ccaaf10f21f963328c9684970eac0498243018e1f94125850316be27b45a1424b990e28645af8b810cea3bec33388bf04962eda049c34b0486446406383ab1786024c33188190d0e452c42a8b7f22822cc474484c1112a2ed2121c34b04851fa635c8329079d1e8e2ed89be8c17087c08e4355885e1702121c3550a86182c12187a32206266a3d1c95f06aa215430582430a86198c34384c1138a21244c787a3135e191469f81931ce625f43f48971224e280c4cc49c5848621241d5899e935f4214655484986aa1304424860a92bf182c1219119133a257c1aa49978cba211e2c08fd486ab182c121835501260eac5d58b4f1df217345d087e516ee268c457877786ea055c84443558486182c1d580930fca1ddc42386650aea265c2838ae70976191c1aa8f44932f090c30580930756211c33290610ce522962c19160908f2d54873899e8eef0eac049860b048641b2305c2430f621ddc2a186630c16452c3438846912b1fa485a8f990055215633184c3034e34fa3bbc2430c1645a43bb8c870c15211e2608cab09ce04dc7eb8f29140d210e20284ec8eef090c1d58a0e8c17090c18dd1191419090e18d884313da229418d884313da0c6c44a851110aa452c34382430cc6150c3058cab09823b4409b84e70eee3f5c79488468c1709641ae8d0d0222182a452c855048613042a1879f075626ba44ac31b190e090c2a18855063643bc6554855872a0c6c42a85110a1a22547688850912b215488c892e90ab0c6c64388551da20eac4e648558636321c12148438636225433185431da2130469f81a710aa265c33288a5192e210a452c4c104b2321c28884e7217622924cbc8950982198c69f81a707560c6c42a85430f3e265a42ac4c10cc634fc0d38ed110aa14448b848958636090c3f28665190e144428188950ce617341ba89c516891f968a581a7099230c429f8ebb0a6e15742ac83a700360084014845f0fca033a501c81f1f3245324afc4c11093150c3cfc2590f3d0c6e04984c10636150c33191191a7e470c424879f04b20eac4da4849875628b23fac5490ad51e7e1ae83570222190c8d484ec8c170fc4277431b8126150c3319119098234fc0d38a01132a32745c64243872a024c1d5911904860c6c649879f0c1646fc4f0460b932e439c501431b931a27ec12c8e6f1e5214445b388a104970a0489e424381260eac1218503049626bc48e8a268497024c1d582430a06069c1c982a50a7e30f4224853718f212e42a4911c8487069c1c982a5152a1fdc4c687f516da27ec12c8e690f4230f41dd83b90b9a0844102830f0c16468a049c34b0126446406383ab17862e745ae8bbb1d122ed4121884916fd090e8a58819034e14fc1c98ebb0036) (ReplayFast.packedGroup 6 0x3752902c69703a9480e0df8da49327264c3664df380f601e46f95015892240527cdc03507aa11a47cd80d300d548062a691b10d4136966d481b91b4937ae0de8dea8c430c2c31051ff804a04e28fec519035d47ee35585c8a3f30f5c2448426a3ef00bc03451f58102212a8f6c01923d947ce0fb81aca3e33d4438751ef8b26474a8f6c027082d47ae24180dea3d317d42cb51e781ce07b41164eb580863ad209fc043027d3dd6073822c8e6f2e5c5ab850317690f662d38f750e461cdc2ef400d801a004c1ec472587be45ca304c7250c1132f62f68cbca3cb1a4417151e39eda0a628f0c5f105c5063e0ab818e85b7036c16d806aa3af23f45018ee2a3a7014c13649318c22170a47ec581085e17121f6c6570a6614dc1f6917291eb196c27c48e38aaa066c7a88758855323f48eb88e3125a474c154907112610aa62f682a91255238e47188fd11ea477e19c91dd86e24496140829a91eb23f4498837d1266449448448e391fa238c8ee8343072a23d28eed0c311c5476e73884e6a3b30a944d251d3a3a623f27eac3390d723e8c31c859f0936188c7ea830905360a741bd804700e9475e1be8932a3a70df44998ef923a624c42ee8908a3ab133427d51d386fa24cc33286b9067218e42fc86a2a29715d48a5858ca3a3156c7b24ff585de3fd28e7cc1d239b125c27b51cb856e024a8e4c1eb01de2ff274cce990d6a12d25e9c03101ee06e406c819b17a601a28e2c1e91f813f6e2478f7a824f1bf438581269f2303ac02e81fd063d318624483d70849268e07b81df033520462b381e302e51bce01886f28ff70f2c34d47ed87a610d426c83fe8f6314ec7ed477d81b601aa372c54318c104261a18388804313248e240178d022044372806300c2017c00b80211f5e13ec7c8864d0cb613243f681090ff60dd43be89a30f6147162ad84fea35319641b751618a7614c28a5d1a3049e0a9417151418be21ae41998638a21f17d4724859c9cc700dc7314b43812e2d0a4afc53f12bd3d262f68f489f871a0c7e150c78bea40ca653c5f3194d00e606b80389833035460c49cd8a7e273285dc5f5218d1d9e0b18766821304241b7918d22c141d64c98276a0b7011476b4ef1a21e0efa761c2671f61397602180749bc717b48de4dd581de23623ecc3430ef7045c1ac464988ae14c20c0c3a50746033a0a9c1570319031683a8adf0a1a2d3a04ecdd51ade05846f1401f8bda027400f809704ce420a00fc09d04de15142f690e30126060400f840b144e165c32b84ed025e0314015401f82a602740c0826f0c92007c02e805f0176030c09f822d0fb24264011819f0ef5192604e826f0bda438c324872d0b2e15f472e48099a562022324c09d04de17b487184070c9215ec72ec65700562fb60ac84fb229a13e2324c649013a09bc203866122d11f9e14086eb82b20dba324c0930bda438c04e826f0302101c0158159099a452c27c419d9406414a0a9c09d0a8a17b40a9840b1cb9054e0a990990046192464387e682a7027413785ed21c6054c2cb86570cb215f476185ed02a6165c2be86590cae438c04e826f005604ac37585ed0b2e06742be872d09522f8c5f64ec3805604ac0d286ea97db159482d4be582a20dba0a9c5ed013a054c2c9840711ae04ac32c86570dd617b404e81530b26101c46b865901260604083837506de09f484b4153813a09bc2f690e3080e00ac09580930302198426681531406414c0878325212d09be2f6840f1e9106062a285ed0cc21ae465e8ec30d36165c241818104dd02762f690e30cc20274133832f0b3e166417486510cb215f4026808b17ca450400f8ba0944f15f420485968fc314fc513475f8b3e16642be8414813b17b43af809d0e5a10242bd8ce321c636045d0475f8bda438c33085ed013a150c5f687e121761a246718e711de2167c2cb84ed0cb204bc3af4ef1813a1f84671840917411f8601187e099c717b4649c4111e912fb6049833b17da12ba3f0c7e10fce3a243ee4bed864e0ce47774a9584f2093204ec5ed152a3d243968bed19c6167c64990bb0d2646a42f68a950e5a2fb404990bb0cc232bc87d8f490b3e165c2be865119261964062809d025600aa04ec375018a1a4c04e875f02a206741b7827d0769324e35c90ba97db17b454a85970cb2167c0498339064e0a141488c9297a73d443694a958bda32bc54a91c517a63bc40608f791d1e1d845f691ad238f055c27d4ef18bda2f4c54a8caf1eee3bc45f651a9a35246b25f6c5ed238a42ec344866117da166432c8be5008e014415181db06ea46a25e9ca9501260cec7bb8bd2a38b17b47d8857b05021714134893e97a70cec19c85ed195e2f4c134841507ba13ec0ad8157045a46b2797c1fd07692f4e193833b067217b433085990ca219645f28017008e01445e9837502ae2d640c34bd397a62db40ed4bd3819e2f4c0ec4bed8d723d1405e822101ca2fb2513ca270a6e30340fb80ce952b17b465786930d1a2a547a290bb01763ec42bd8eb90502171413483dd14052a562f68caf06762a54778c2691cd23bc254ac33b1eee17b40498f2f195e3ec42cc857d1cd22a547b584f6952b1a4c2f68caf152a12bc4a38cbf16d93cbe34983391e8a088479751c381d60a828d9c10503b146b60ed81d7020233da8d4cb6d0ec14656028813ea31f0b0c5c4c0bf1711))) (q (q (ReplayFast.packedGroup 6 0x36646cd90b31d6e3e9c2ad8e970cf22e0430280c516262ea42808b6a9deb00cc77a80668027004400981471e5609ca3a3c7450e8e3aa47928147001e09ca92ec43d1b3520861f18820a4b716a46cf5259830a364a92bcd9124ab0a5c6c9431d858e0c72929c3611b2542062399080a4a3127403185a719de363c11c845110023d3c16386d11b1642cc2398d9518223514927c2951b2549361b18d92a4971b7c6595249850e364a6d2cd9b0876367a64ec615019d225e19d80eb05450f161e2819f993a067c289850d112d06ee6d281ba9b7b05a40b781711b79491e5498901023e272a450c78b1141068629f81a0a48b2ea42828b6aa0ab32d40468c3699a3350c69485b319993316029841a828301440a0491f923e169c2d48d2c923f33442d28cc491db02345ee48e7809a2d6a41bc837123e046c473452783ee149c0d8478ba0aa1e2c476410b821606b2921c0eb1cb9490626c843510f948fe4ea86bf14793bfe2bb8efea47b083476f50c3a1863ec291dc281054148de2a281d6a46b047c26f523381020aac62f52318a924832815c11721b93c2e2fa902a9cfb0aac8d14de9865e18e26e3c5f71cf9370e7858dc29b4f369c6f481bd1b8d48662f68638a40b0b1c6c851f39b1616246ca51cd899214e246bc5f311ad411e140832f0be20a6c14e83751eda0ba2672c5f119c939262a0840b1c92329a619c027099e30cc8f985309afb1a1c33181a70ff6075a68dc5f50822411a623c2e701c6026a60ac57f04c6329a089c34702260d6218bc2d9062d1cfe60a873e942b311c4fc4a1181ce34824bec97d1422174450a4c4787fa27a2456cc470b85052e07a814a811b35f40468d1b09b2473408d92050a0e198c64e43bd877a22b217dc06d05f63182902c65f0cc222f47a188caa39b48cc8a5c5070a1621426bed14b1a36197c33191cd1afa227a8e6c08d02c605b40b78d0f1a3602346358c9f180e0dc48f3514b8cc6346c32f8b53112e144c64e4d1b86ea346a869c4431a3d346e0468d0e99db03942418c6c9963047c48846158ac218524ffc933023e2d4a33dc67b21a619348e780ce9123197c331892f0cc2418412c876596ba40bc5ce427f8a0e1d920a9c37502a505ee579902f15b505568a5896c811b04440bd808d00e603bc658408d811a09fc088889102aa19ec8e6427f8c9a09fa448d0d30d1e1a5491880ce8ecb14345a5417b82f6198c64e86610cc6141c91d417b811a197c331817b0876111c22083c50eca0444448807113fe2d6c68d8ced239b0dd40c54d1b830a3402676c17d1a012d6e33086630ed127fe32684fb02fa340a448d0d30d1e1a5490c8bf917f6125c74780cf0c260c9c31c47658cc2198c0398bf90956104a0bdc1110cbe198c57189df023e046c488888b02f61a5c10e876482f719340bd827f893247320bdd0d30d1e1a540bd9231240905ee3268c98811b434c08886610cbe193491a8b5b246e136491e8b1713be2c147ee811f122202340bd854909ee10c425a408d8d2e198432f8663017e02f40608073043a22444ff81db177a022c046906108260c54676417ba1a61a5c33086630c9a48fc27b84f91a3610bc21881550832033c038804d00a609fc0ed817b053d48fe869864b247e481421884a70b81481610b80cf03ee481291fc64b04fe0c2c2e1523d96b648dc330865f0a022e7432f92398bb22eb291bc6610cbe198c91c4b5b8cc2198c91e92370bb617745ad523d8cc2141c2818af30bae2be291ac661246a48f4283850b1112175c441523d8cc2198c91b923b8a26176c44c52378cc2198c56d85d715c148d6330865f0cc648d491b923996ba2dbc2ec8ae2a46f046c91952358cc2197c45e88cd0bb2222a919c65f10c214244ef5231864e0c2c31c522f82b613e233dc64d0cf548b65a68511113548ae4308259117948a60fe84f8a44f140c28588aca44b248408d88eaa4472d745b785cb16c927fe10f89fea43b185c31c52198c9a055427c81f10311434e326805f00c613ea833c3271bab09f415048b1918a046c50f48918d2e085c06780e303b521de3098dd4908b184c31c47ed807a1fb21dec891077a0dc443b43bd90ae0ef41d58868877b48644558f8711660ef445885d71e76093c9108845243a26941dc82a521a5408604582e897e70c348a548af8cc62fca448d223115e0eac42b8869243222ac1de88b10d06419c44085d71e860fc41fc90211122225c6448657212a3f2a833c5750502175c2c6824f0cb2170c2fc9067061a0a6a7eccfd90a61488e38688b2a43b486445583bd11623e1c45985d7243a17dc42288572443096479d521d8d22487476688b2a43b486445583bd1162175c45792191156224490e919d112d487626083bd11624864455910b1ff622cc2eb83f12439487e2fc8628a43b3d0c457486f803621ba90dc04901410ef61de92191156005c8de85ef11220fe444043bd8cf222cc457921911560ef44405219a43215ec2f985970816225c207840707e2198490d8017033e3e7c8b488a2a4373e1c4595219802e378c25652178bea0ba290ac267242717d42cc4e2b81ce089a0cec19d00550bce17a82f305da38aa908c4c1238d483e33186850a761a6a8edc54323b548362608c98a40701442734ec38bea3b0a6f5c4a70c4136969018deb1b49482e2f9859ea413150c2765207860a) (ReplayFast.packedGroup 6 0x12404d42ef85023b8c0ab89fd0cb61954327865909f213ec84484a303fa10bc06790ef05fa01c41778298800b00147f483c10bb617545d943c19fd22efc2c38fe910910ed63ae859a86ab17c41329082863f1ac4193921c863b10347e543058d061304655921109ce04d4096842f14063f5a180c5db0ced0bde2c0835485df013c022818c8567144c33b42778bee0ba211cc24f1e0d08ce013801d027107a624a8f2c83bb489c916414d893e348a0a4c34b19d5027604e81491b7e05bc6a9414982d2058c6a641479436174451140d18686096436e82ab083a06f41ad40b78bf6174c31440b38d0e1a0c19283b4815717d42ce40a787e2093c68640a58bee024a036c6930d220264242406b8616339a02cc47b2219004e06e80a4800f0bfc5c940059a2a320c7ee8b168007001c2de8d93000a49346c280131a8a01646c48165000603440358d8b0df61b4462a80b3029901ae00282ef0522364202cc00301da001e6c8800505de1cca002c005000e363405a924d1b0a000c068801324963512003c0b5249a361400180d1002635149248d8b01de36240b28ef4800b1ccc0038004801b01e40e24005a49a36140018059001a0784002400d801a36449268d8500260f6c6a24059a49a361400180d1002635140558cb2801b49346c2800301a2004c6a280ed1f1a3622003c0131a8a493436f400581de3622001c0050006365c031849700b201b2002cda10006365c24b80050026351402c82391b3d001602c80031b2e018c0028da1091a366474b8bfc800b00146ce80031b2e018c4d940058006365c03180590926122c6d08d9906162ff2001c003016a001a001c0131a8a000c0a3806b1b1a0bbc92d80051b3d001e006805f014e12240038d98814f000c0358d8d05de051c21640078026351402c8bfd24ba000c0358d8d05de004c6a28147202a36846cf83050b52363c22887231e9e1d243688429000e1df2006c41f000601ac6c682ef002635140a380a70b4200346d08d9f000a123c6ce89b31f5e3602006c00300d6363417781470019029e001806b1b1a0bbc0a380a71b420036248800c814f3614001806b1b1a004c6a2814700b2367c2d4843f06fe3fd43a78d9d0e86029c6c784511e9e1b4436f806e814f1f74903406b80d60c046c783091b42000c0a380131a8a367c31392491b161db405385e30e623664112908118223652035c06100b22ff46cc80b700d6365a05bc06100b2114a035c06100b201ac18f8d9c80d701846cf80030026351402c80cf093636842d282f10e3e01ac6c940a785da0c72035c36303d23612001c0031b2100ce23984b08007367c2de800300b2169c2d48da11b2e0bfc0a4400380263514053805f00c2018c0018d8d1b2e10fc6c982911b1608cc019806b0da23d1c7a78273016e10aa053c5bd014e368402c81dd05fa033a0eec2f70026351402c80cd090e07741598005887e00120eec0131a8a41d40ee40a780b21d52052c2f11ea9004e92b924f014a368402e80eb00b2004c24b80cf1b161b3c6cf814704662004163871a814b017407580590ede004e075805d00b2004c1e08da080db0c2c0674013a49e362c4c9827680071b7c6c281471b2201641ec851d1b2e10fc05480a5014e000c6ce842300c236342d480130e8e109a001c6df1b0a051c6c8805907b214746cb843f0152000c0ee842b00c216a46c64003887e1d143a48ea90db63ee4001806c87b3051c1ec41dd80b203440a38d9103ba368428e80cf1b2e125452983d71b31294e21f881a91b3078c699475581e207723a1cd891a8a059405480b5016e1d0c0308cb31b191d0e02c874305fe108a3a1cd911b1235143a18733a4a6363238dc3031b1d00362d9800c885b496c006cc35001a10b2367c9931b1916f63998d8c87b30bf46c843c38b7a1972159c51d1b2d09de6c682331b2e3dcc3918749092216cc6d2842a83bb0bfc46c417d81b205c403440fd85ea0aca02cc0591b2203f492a8d4480b3016405e87551b1a0bbc6cf80fd1a8a032437480751a4247cc00d801d005a362c119817d04e61c6c367825d058a0b1c15e8d8e82fb16842d48e851b2d01663aa8d8d01fa35146cf924f1b1608cc186829b07b2362406e82ef00b207740ae817d1b0a0f0c0fa81fd1b0e367403c8f55181e09dc24582731b2e36642d087fe87871d546c682ef078503f66cf80fd01b207bc6c440fd9e72366c223806f0da2315407e4277816e1d546c685a904ed1d567928f390ea9051e06e80db1b120f646a240fd83ba07e40fa8d8501fa051a3aad2491b16294c4c98d450066036c03386d118aa07bc0fc81f51b121d546c24f399b361b7c0b881ed1b113c964c98d4494a71ccc6c847558eaa361a399c28b1b2508e603180cf19de0bac18382fd1b1e36346c882391e4a09cc06d87230e66294c2f192511b313cae18484a50c3d0f661ec8993851e364a1eccd9b07b2039c02e849b13263ce46c749939b1a367c7958d970b52497c6ca844113261142795cd8d07b23cac6c782391b3e497c07392591a4201d46c591f3003a00b47b585a108a21c6c3678d9304ba0a5c90243d987b2497e92c86e887b3367c6c68da11b2a497c6cd8441249e0f6292fcd9f0c4e495a1eccd8b23e60f62795c4a501ce017479c4f258b52169c6cb876f1b413a5e6d080bf0922124c2468d971b3a)) (q (ReplayFast.packedGroup 6 0x199c2bb8701200d40568178af2a01f28fc5228a3b14720ff46aa8f9e9fd315d422684bb07fa136c7a18e73187a19bc3804f398d263b32708c4b7159137ee32d895e9a13183c7fe480795c6201c5824cd790a209644414cb191ba096448547dd923a25c21f5ccb115c50f8615c8545012e1f741f083eb0a551f7600b802b072246ca3e3c017201e325415c8f388d031ab42fc83870c86179a061c4050e8d005e00b8fe881771ae4031c5ef1665005e1b8801680c314ec66b405f8a32066a011c5f5115d005e031806100be342400b80230fb9005e00b86812131005e80a9165202a008c06180bb00c6018400b87c7045a14446fd8e110b52386280ac3751fd13fd62fd81469fe7025c13b4fe980c6018402f8ff309f527b611089ec9fb301448c24fd7a4722bea774c37b1dd1088e11183ce9fab0c0c6ce46c189521b027e5c5fb0c513f2667e84fa9b871a5434786389b4f369c6e14fb994ca0b8a5dccbb91776427c5e84da79b4e06fc0dc8da29f5f1a3c1e74fa19e6a41827cccb7f0a9a2e727cacbad20e62d427c6c081000506d60e9809303693e0e1638dac9ee7106420a85f31f6114a6294849f22c5194e27d8faf0ca6196c0ce4f719ce213b27b4c3fd08e106768c6819c9eab366c2754f418d0a197479cc4d1099e00aa6f4c6571bd13cde541890f041a2be258fcacd163e0fec5974e9f8b9a3d0a599c66316653a5e74b8e9e9e6b141c28189709e5b09643614067806203640b58066909303c425a4837909220da795c0970bee304a792c1930a6e1ec424f90189e2b426c32b8ca69def12ec0ca8ed509ba159c76f4ee789823b9a67ec3dd19fa10ca773c4e724223b9c9064ef580723cdc7b84ee787ba453276bc4c1195648446cd83dd09cd21762ed885c9d9715c4765487391f2045c4394ecb87e202aa6a4c267065e31dc67682e89247189c1dc48a182ce35223c5c78b1142248c08b89fa9d6b05640874e9d8c7a39ea74bd14d1f5d3a160ca889a9c3f3a448b184fa9c13280c7a049b984be099401541419d7e0502478c9b911e2213a4dcc117023226e26f5cdeb244a046408b89f89bd7227c41c811f10c137a608788469bcb19642e14ddb8d86291244ad0a7112906b61a191788217042c76581ac964b0d7c27d4919965a24647828b2491e3376c478811b1059376e08f811710cd3716264855b200a3fb26dfc24f0d8536960dc83ba9b43099c63b4d9f9d1e3eba6cec64f0caa196c7e94cfd8ac233f21b3c65906ce170a6cdc12d026a00aa5e9c0ef17a51bce0ef86f288530dec2144c3388b230ca037c0db00dd36660f8822c9b2f17b47ea4d73804a35ca6cac4891f41108e35c84229b2716fc795400781e2001a421c5411085080e7a682029b231aac6f5417582ea3ad26c7c24123dd363606991f69b170ccc8f04d8982f2479a6c3c1632389268e0dc89a298d317c46ed43db8a7631a21ecc1cf07b107260e483da9b0b07cc78a405d80ba416a6c0c23d231d1d9e07a87668fc313243f043238be20c8a6b9c019224d354e7c191bc82bf058c0af4d4d8d0a45d26a2c5f521a1348e1a68f9887cf0f741f384ec99673da472f8086835f13047689161035d320e0708fc8977f013c76b4a258306490a511c04d07be11ec20b4033892a00ca509c0470dd247ac2418f7904ce105c20983e10dc928260fa8cee901714b475240d781ae202c04149f5826e04bc42349db8ce618ec31f858b06b20fc408884ea9393140c2b4485d8ce218ec79e47b58b9a2c220a3d119144a051c51189c90f6a17b442e8a128f6b27d44e481471446446451287b513b527d688c8cb2939344645128a0921fa276a4aac645071121762ed89da828f051c88c8a251412217484689f4828f189488c8a250bae284c5df8955028e320c4e491150bf244d2474c20d1d3921763129119144a453c5048c8313921304691885d1da223a4106856d0a923262699c55b0a763fbc8598c689a4744645128f3514113456186862e99d717c44574ce7812627062fb89c099070df451283a119051d3e3a79140943719846e24275847a09d23dac7b50baa46f450d4cb3944a320e8648a090a1a276a61ac1950a41309e08891b4982315ec6534bbf9446051c2eb8bbe981f19847ca4bd3893601aa5dfcec314252ece1f88f209727152476e4b2188161cb24c9c5f5065634ba44dc11f038121264248bcb0c062f42424c5fd0bfe2f1a41bcbcf17ae17ec5ea48019c1237940b28d728efb01dc02a80d31ded06862ae81a08edf020416a476d8b060b0a3a7c49b190a03bc03547478a82139a076c0ed04590d6e1a1835a8e87069c75d4741898232ac2738051082e0f741b184fa8e7b156c6bc47339dba321c2b383ba8e6344842c647238c06092a38fc5d90bae2c6a38dd1b715c20fe459044a78d56129c8a946fb82da1dca379c16b17a51b7e11985851d92006c09c46cf8d6a37a22dec6190d5907de0d681b303ee14c22c0c07f059236d22aac02500522d0446b841889630b341648e1e884b20dc2128119023e216a212c89b022e27ca054c5150ea21cf47a38711084a02d4054821480d31d043698425015201a2246c48b0ace1552243c0f70de5114e21c8c2718c1114613c8ee2885b0aac8ac442b820a422a214c2231dcd109e35a867c884717c4907441f9fb23a4a1edc10103d606ba1ecc0e10783) (q (ReplayFast.packedGroup 6 0x4644724c358c2a060260ec9111ffe243a071c0e3013d005e00b8f7097fb005c8044653802e194a360c0170d812fce00b8f4097a7005c6f4419d802e06725dfc0171ea92ee600b8ed69743005c5df49b9802e26e2580c0171b352b9e00b8e0893eb005c4fa4adb802e2f4a504c01714111d3e00b874e8277005c09d4305802e0c121dac0170769053600b814c8aab005c2aa442b802e10aa423c017108d265e00b899685df005c1774ad7802e475a563c01717f9208600b88208eab005c3aa406b802e01aa558c017193929e600b90ee8ebb005c3ae4a41802e378a51bc01723b521de00b88768303005c0c04a03802e473a3f0c0170fc126ce00b91688733005c1cc499b802e2e824bbc01714051fa600b87e892eb005c8a4496f802e43ca46bc01711ad25ae00b901692b3005c63a4955802e349a483c01719dd241600b8c80866b005c19a489d802e30723ffc01713651c6e00b8ab08653005c19440cf802e033a015c01700551b3e00b8e708c2f247457d45258b9a354c48644b7889a39821f5c5f11aa50cf608b90628233047c08c8850842f14f47f640bd875602f20aacaf31af6242a05ec4b70cf2085c05e853d1b8a085c25b84c90ab647447ab810b8ffe13da05ec017096e1ac41f58217017a2b6c571852502162b7c2ad86151ffa06047ab85f9067a2b746e291a30b9a1a6415581548a4b2b8c53c810b120a2b6410687010a49042e3588adf1ffa1c6c8e840bd874212dc35883eb042e1a0c44e89070992156c7fe8f570bf2185c6e286990d2e3f4c367832f05c63c3486b80bd021613dc85985388d9f3d5c36789551cfa2c4a4aac7011ea6147a483ca7d15e6242c80a8d7a913b085c264855b21724742367c97912d625dc4ba83fd1d3d12de7c383eb042e12dc367889d120e156c29e895912aa25b62fb8eae92b314f4326853120f61c6c5894907950a156c57d8701120e25564bc853d099214c45898449055630f2483cae30a7a3fb40c983890c8a136c26e83f102220ec4483891d9d9e2442483c017012e1f3c5a191c903b122761f582170d9e14f444e863f1eba3fb244ec89d15c232e457c471b8bf21c6a44ec2170e023ffc25b471b88923c8a367c3a1096e085c3678ae1113a2b8a367c4b70d9e241c58b871b20e645aa483c217113a2b4c4038afb08d611248e889110e0235ea44ecfff0e031cf41e246cf94ee2a14481824314f512de56d8217160a275c7e3873d11050fae1f58a39147a26dc8d7870087d728fc10b86cf148a28e41f58a37147a35544db8f0511de266c48e895a87d71ac451c8a3d048617346848a4084870ff463984b6842f090c33c821684870e841f58a3915b6090c4b68f2d13a114860ca8f570a9225542904243802e090c10b83eb147229e44cd89050c2a2b6456b81950bde314403f83b3066a0ba412786c313a114962b585491ea63d5c56e451f9eae34ec4ba8b090bf239f21f5c3eb0a3e2ba457789d312de2564573451f8486085c44e83eb0a3e24bc7d08f2d2029147e292851f13be1f7679689788a3f3d4c28f91bf0fb9147e4ea851f13b114962f78b05130a354c57f43eb913a085c1218ac713360fac57789d315ce3c1448343eb8a4a24bc5808afb07d63bdc488499b865e3fcc7a58f188a4b12ec29285451335149625d8f9f09ba0fc4088899b012e2d0c0ec84490a492c0630a83c50976140c4848c350a923d5c63c451f8a3e15a2563c5ef160a2bcc28189d71e0a31f448581110a8a025c19781d905ca27260c982a50661266e4cd905f122239bc33b858909b5266e25d89df11ba30d42a48f531eae276244eca3f148a28ec51e91bf136d085e7c382168f6b0964398470199be219230dca3f0bae290a10bc3a10486085c5708adb15c62b7c30d896d113a274230dcae30bae2b7c783824f0bee3ffc7948add05020f1431783751dc60c347ea82e289bf01c40a94217842e2ba45768aef0bae27244e942178d9e090c4cd87011772001448187b5162e085c4bc83151b9609644ef4217850212ec44a82171bca2bec8d7913d1115085e00b86190c361b0c2c484df0222046c1f587cf042e222a3dac5d7112a46fc57c470184861b3c4cd8ac716263c1c7a183f10e02277c3da8af789b20d623dac4bb0f6a1372567c5f7012e0b9a565cbf30c552b1e56390730ced2b1e3678243133627244978ffe93932724541cc730ce5272683184d91ffd266e582899b000a0a044e48de513ae3f1c89e88829393005c14086190c36275c1a18fc70d8640f41ac8883049e242c0888375042e0a6c14f87cf01d20cfa4cdcb05202a19da367ca3f14861b3c52249039506175c54247b5849e277c12c83eb12f22d0c7f980f1215d1c061a189de8d9f35547ff45a38be21b3a121c243070b19e42564243895a090c5628017158e12ec5658a37070a3d5c2a481fd159e15d461a89030b4618fc1c38d41054a25ac1d886150be20cd44cd80ce8b47191c1a189ce870b2b4c5658acd0b9a199c7084243870a2ba456b8aef048645bc5734385a01e12b4380838515be2b8c22685750bd60aac4b68f290be2354c56e4385870a3d5c2a484bb1cf63d5c2a48b1313922bda1c2c4bb16021ed45898b0d0aea11342f58f231ce60e142d186468f6b3fa43da4b0187fa3d0c7938b088e03403c2568adb160a12ec580844d1ce639ec2a48f5715fe) (ReplayFast.packedGroup 6 0x17022ddc5bf0b7613ec0ad836b1a9a1cba1b3d20309d102f6035828111fa061c05e837106721d3c14d923b008a25dc136836f114a0e7c1ce8ad70862033c50889a91f5e1dc205ec06b017a0d9c3d1860f12e51e8e03580bd06ce0a046f285c70f46276c7f18c8714fe354c34c85ef0e811e8e03580bd1502061c42887a313a228bc2a49188945f01ac05e836713b73d5c4b9cc8714fd214642885db10b10d9e03580bd030e457c54040bd817a01ac0c38281033e13041b385c31bca171c58184311fc607f409d8b3909d2139c3a089f515d233b42f784ab1b1e241c1724367817a01ac0c3819f0bf2183c1b38ee10982198c27c922f09ee02cc2dc8a6686cf28bc28889da817b01ac0c382810cda25cc3078f571aa60ecc1d88615017a0d9c2e38fe30d3217bc09d80cf0bb61d0407280eb01de0a7486e91ad1eb525ce5558c8712e52ce634c86930c712c0e14085c70862170c32586571e0223f427c922f02b204ec42387b3197604dc5d0817505392ba6374829c9557321c5554ad78cae13cc2e24aab80d6061c5178ed313b524c65d084ec8f67014c59c41878502055c1ba913d15ae24c43d98de500e2183c309829f16b2013c0c347a38f46271a498c371067248ec8ee8045050208741cf8073108e0e7449880ce950327542ed8a0493a327442ed89f094ff27842ed8a18945f2e7c2ed8afc93b722fc2ed888c936f11241ed4973950e176c557461783fa033a035c66d00d600122ebc8c3196e2f32035c97300d6175c2ed866d15f2055430b89b70fca22224dbc281073a44f46f28ff7073e10c45ff80ce92e701ac2ed815512e63284177c37505dd25ce03585db0cda28ba46ecf631f111fc64bb86eb027108761a78be480d725cc336800511ba01ac2868b0280d7237403583a113b501ae46e87f1155601ac45d9137160501ae1408375136e3b8c10e8de51fee12940354a7b850223f246ec8dd0bba19b460e8a2f990e185a46ec8dd0fe219b4002821f06e626de140815715ae04c40388186927304bc00b48dd8bba1fc4336861714fa321c46e817a8fe31fc449c85dd12151fc633680050fe226dc5cd8ecf155526de3f885dd12e63b3c53e47f1936e2e6c58183a10fe1276e6438bc0936f0dc4140866d0bba185c643817b1a122b5c0ab813500e206323f8c7f1178125ce57985dd173525c6265899692b712ec0ca8ea091df15247da48dd95e63b4c768888290cb17c486a482f812e48da3eec2ab234d1f6619591e320991c7e2fe8aca8c2f0554583871f163105560aa80bd0d623b32292c0ef0fd1147e1bd874e817b0e841d5851f160a055405e89df148a1f7434186b119d6185c542452199d6024a28fc3ab02aa147c53e89bf145e0d0c7948a7f1aa617c45408d4112c5147e3ec851f017a055429288651e5220bc29086c304b23b3c4b84521905e06dc69d852090cb219446e86c304b23b4446948dd9da22372432c8ef0a862192481c5ef1aa521964db910312b514963ec851f017a14940aa483387e2044465d45258be21ac490785251e5220bc2f886830d6233ac29086c30d7e093c088832f02a63e9c860482f9d9e28f2292c6830d6233ac2f885251e76093c7949047121914864e9852113b11f6628f89d7147e0d0c05e87d912e631cc4858af310661b0c1ac82cd0222314466d819515d11f660aa86b1017a1a0c675890b1d9e2bca28fc51f02aa02f44328903107e1a0c3588ceb0fb220ba481c85119ae1b0a3eccecf1101186e77881c68a3f0eac28f861b0fb2291230dc51f1ec226fc53d81170a22437228fc51f11f23b4c484451f8d0602f40aa86b119d6150c0ae851f1a1232ac260811118ea14441d5923e8a3f1a0c05e81550d6233ac30d80930d061ac467585430982276c481879f13be3d4c28f49db92c61e7c4df451f8d061ac4675854312061e7c4ea89b7041e15ac2a4851e92073b4c4b8461b94fa3b4c579415587420eac30d8cdf02aa29f405e8a85120626fc439c4c113b5186e0aa8a2f0c3626fc43986be921f13044cb41559f0e186c05e8155193a291458b8afb122220cc186831512f2277c1a186c306b2093c0888cdb15de0654628890f00fe1a641744c9d9972186c0aa80bd19de349c79b8c9d15f134ee29d8dc49a4f13042eb89db0ce618ec2c583f11976437c08889d5136e48f44e94cefa06213044ed88dc9973186c0aa890b15e6083464ec0bd1e224832487c663060a3b9a0aac61b02aa2c0c58b8af91112243c2888677193a27720aac61b017a05542608d091a4e33bc6508cb89a4f24444178511121134265828c1da1462bca0aac61b02aa30747ff8cef948a222c3ecc7d913bd307630d8c1d121532762eb902b11113206190832d019d31e603a829c935f02fc74a48958ac2033a2dec5610b79186e1d083ab0c351fd60888c788c373e1c05e8c9d1902186c3fa88950686150c4d74ca18bae22242888af88feb02f47688af314fa220c1078af3160a428c3fa4c81817a3b4405e84c1017a031c0888c81017a328433b8cb9997214444ed88509973276c4ea4ca1817a150c5828c7d13ad327605e8ed1017a150c33186831956130427b84f9025e04dc27383dd13362e84122836311c9320652286bf13bd31f6880906298f31f3c6508ff298eb277c3cf897898e73b4405e48e5853e0a6c02380e900e9186e30d8a448233)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6744bb83dd0b990d961f8806b06ca17442cc857d076917461f880090d2233f42e6cfef13a10ed60358009195e45544e8855b0bae1a4c4154365880e0ed40c3c5f3030d0d7e08c87e500121a0c03586610bda0ecc30a83b1063e438c09d80cf1d7e03ac2e6836510420dac1af82a086cb225c1b2829c82331f9408c8425804e0ed62668bec8233002442283a100d617d42f986990fca1aac33683b5126210942cd83c50cae455408585d702b6046486e43b580d60024330801d0afa46448bd83b4884b01ac49888548233044408c91450126370208cc4250baa174408c8ae0905720ac27b485580d6166c3f281570215211603585970b3e15f449887e50cae2fb2415cf6b0d591aae2f686b1076618547ce8f49027615f43ae863917c61aac82847e580121a0c03586610af631ec32984c11a461ece397911114f62112397c4090e5d194e035866100121a0c2bd8c7b050244d476188fd126244447b983a1000e1eca2ebc55b181116ee2dd85d122a116ee4ee85d51439131e42a84c709cd002632985dd0ba2175c004806b11ae2c3c03585bb0cca19d42888af48b7716ec442466f83261b720a8c5430be63324905812f02a1194e33786530baa002458c87e515f1194e337865300122c2c28980090ca624da337c6530cdd131e26284c7126119be2eb800900d616ec46185d5111116ee77385bb0d32289a329c00911ae01aa2ebc65300d6002446b866f0bae17444f9465380d6002446b86530cde175c2e8885b196e28822ebc0090cde27dc00486530cde217c285806b0012235c32989850bad19be035800911ae23242e888c1105619bc2858b670efe2d82415c8c111921744035800911ae20ac6438b66918301ac00488d71192174432988c71e062302464c06b0012194c46b89b3130a23242858b711d122da2464c8cf1d1223224d9cb631f8e230a2ebc5d716c5194e035800911ae194c2f989db00d6002446b8d790a9226ca329c00900d6055c46b865313a20fc4085859693a327442e885dd15ea2bac5388adc93a327445768af915c229c625d850309b527462ea8ba316c62e142868f9e8ca7002403588d702ae042c32949b3936617442ee8edd161d26ce4d985d516323a2458849b39dba2f32329c06b13a2098413481570cc226cc329859693b729c44ed49d180d627442f980090959276e4ed8af915c22c645768b111d462b42329c3dd0ca529c62e885dd161e2bd45668b091a3a2baa4edc5d517462d8c59a8965170927460ab806b0b32002446b810a926f321c5e6493184d2098401548d785023df42188621226922de264895e90ab166c2cf86572215211633085970d161a64498472f8af6104439742238a1a3e520a8ca270cc2165c32b86511261043e5f68138817b07f42b2400980d619b400f80090446043c0a88845190e02f442a888d161e2bf43338c96908b01ac2f690e30cda0f145138ce30d9e1fa65f6802a8b9b17b4657810b09f63e741ee85cc82a30dc465e916709361d843f4410f80d617b487180090cda007c4228a2719c61b3c580897700560544087901b13b521562ea89451af62e9a422c06b0012088c2f68caf02ae32648e3810b229a0f747ce45cd8bda3e7453885988b77130464c914d238d149686b82e4865313044524223801201ac2f690e304de088c0ac802b0eba101c7ce422384de17b487186610216194c7478f9c830f167c20388d6821715f474b40bd956e175454340a38182032c11540098cda01ac05e872d1f46014c2bd85ed0cc2274400481870216289c26090ed1366117453c868921123d1403a82810145002605e872d1f46014c205840712ee061c1e282230d0e002417bd0891a41088e029857b0cc2080e130819c817b1cb47d180530af617b433089d1017a042c51384c114f20e7c194884501d60394101410b8cc2105465788fd05ee10bc2dd84f6817b15ec4e8872d1f46014c2058407017a0f140858009052a26a4690410b8e5a3e8c029840712ee19842bd89d1033a0a0c309839f150102f61b9815715ce0e7c111406b8b9a01ac05e81550bb640e2035c8550b9a149405e81550bb61754553806b1da244dc45b406b817a17340aa85db00d6175442a8b5702aa0c7c597896516fa47442ad84c9021521562e680bd10aa2e4c2e68855017a2e6c581893697373b3c42a85250b9a02f45818aa697272e5c581c5d502a90c7e2f7831f15570ecc30a8a818956033a53fcec918f521562e685db02a917362e6885514fe1754583485594fe199c2ea85cd10aa19b4684867490ab215453f85d50b9a19b40bd898514ff173405e8b9714fe143457f4a7f8b9a02f46438bb693b7198c53f45cd817a17342ed8af5161e276c3f2888494ff48349088be92299276e05e85db0b9a2bd42ed85cd017a321c2818add10ab2e4c906452580d60dc41cf839d0672149435c83cf113a03bc4ed885506da13f2517c4c109fd276e0358339073e0e7435c8371079e227429290648f631ec424f841e834313240d04525892e149406742238d720ca411180ce883f130c29d841e93a318445e448458d720ca442280ce92e73d9460191cc914b198c32e868d09d121463318685098619723d1c36700551cbe33186cf14f1170615c82e287530e9c1d480ce8b7f15042df84e909ce101458045bf8a8213143678b01081a13ba278c65709e2) (ReplayFast.packedGroup 6 0x7760a080091cae043c34683651976044477c8d2f20c627820a9c4c1177d05063328009108a07740ab85f5021602ac5a0814102a60eac4204845908a2302420c0df0641199649680091182210444386650ce60eac31f86671a8227cc4368fc7149d24b632d8009128a19dc54786730cce14bc4968b631cd6261a496c5031bca24b2547c6730cce2a3c551494582ae38746cf8c768ccb19cc3328667128a28846f28b669ce303347774e6186e6087c1e748958cae22549044845908a158266dc6031d65196e1d0865a86cb13041b246ab8822102402541438d56336c86f83df0285395e260920d2422055c8a6810b081230526f4c8c1001219b46f4465b9b2e12b227fc9710056196c21784fe9ca709e48a34e4d9dce14ec724c4c102ae466a087c4c119560d9c119810e9c330e547af4e1182ae042a704c1570315380e35988ae9bd33be45c043b59a360ed26f3c543015622548874de5823e418a6f1c0e905d127ce8a589f296c3047c5b04b8b8a1a27724e7c9e70a1a273a4ecc9d90a1a281a39fc73f17150f0662383c1017e0b0a338cdc90a1618ec3384da5811641f20eec1dd0ced366e1f18bf697e71d745f941dd9f9e07726ccc8a7089a224a5c1c683170536565988b7f089a2eea5fbc23f17ed00561eb80151b29358e2888d629b1f17c419a4d838a1621a25e9c65917a52bd6088801795ea005a6becb9d127608345564d7996a60ff45954d7587f6135a6b9c5451e552df62ec8b7c9adf01341904d6b899242c26a4c68300c52a0672a8a811ca132de18690bc96b3425c5ac81d6900f32dc4034c138766033a41ac86f07c61612215c02b0856428204ccc1300920262404c80902a916362c6883495cf2b9c7974d3b8bfe460a697c6730cee199c289850d077934ae87586aa99433284695820f126534ae43d8ca11201349e5898ad3089a2bba168c08105a1342646588cd0bfa23425f6cbed107101ce149807299df028c8354cd7a15e121264ecd5d193a38021f7c65b07dd2b2e2e58aca8ecb1a147c044d789c2135c26d427f85fe0cfa0bdc17b04fe1d9265ccb6f0bfa2dca623cc4705c532de65b8cb916b9332e2c887bf1fc132e61fb83fb166132de1fc83fb164501ce0398f44844f14cc1138538994308241038aa497db22cc106887a91772fb42ee85db1175327621c8e028fc3073c242445b8342116c3f04c9797d213ea647c0db08a531d65a583f7165131ce1fc83fb16392e8e30e8ae11cb520264048d2b1aea2e8a4b8d05312e200aa093c0f5024e3f02619c841131614244254c1d804e106260ac4e70d321672604c5430a8a104a5ffd1670a39116e22d80ce97db23342ec88bc972715ec75c868b0b2d2b865c98ae097cb38cc0b48dde970b35ac5c24bcd979a169c2d48e56979b38bc2d28e38979338646c181651bcd2f060288418976f386c6d982cb1c4d089e23a9010819302fc06482269093125c4244b939fce2e4a5d1cd2b191d2e6e2f98b3287df19641f74b85970a39325c9d05716312e166b784391ca52df61fd8b1589b619042c54ae19fca2c52111d07304462b825b8c6850a7e303a025c75d12ee322200bce49081615042f991711826012c00b8c15013121163338665108917362f885cc96d305544f04b619e7e19c22e6c32f0502173417443bd877a22d25abc1091b4a1afa59ac3f108e12cbe0048ef8962314fc0d383ec960f39242058c1504d6005a547c503151d2c0e1868d2e866b0cd481080ce95f31d748f44af5881601822e0c029065e26e42f885c095db0fc47d94ad18a8a1fa2566c80f156f314c3ca4aa793a2069c8cc4aa19d4a119244ac137025e1d722b1c56311292a0692184391ae129ee0aa8ae4906b20d485690291541280e0668a02821715ec08545218d0e1482538c6871f010a0e2c18282943b14fc66549f78a7a30ca4edc0ef1b3127460138d729367055458341198afa046249bc38f1fa9210e2628842860b198c182490f8a8235f2471c1e711c516061fb846a88a700d42294555861a1602246c01b0aa9121e0f1848c82df05bc243467b81de19ea467c8cf20c109767e8825c906b23fc41a820f1255233e7438f350a1a260a3d8c5f30b31107e2fb808f20390c8617482e706420b0a0a1c41f08be032c0a187b091933d5c1d1889c844719b411148c38d0a13244cb48c1801219da2b0c0090ce509ee2b08180849b09ec15c824c912f068c015435581220d52444c1a903fa14d2442c1a90a6d217e7dc829c90b73c3c7ce485596be140c5cf484596ce140c5d3452f8a5e27ca0a8c40b02a120ae2f8840b206520862f88d488a4b149417147e99f86007a3f2c5f919791f6e07082e48f6706541c646ab883e336a329c5f7166517562bd91088ba3198c48745cd9eda0a722dec13d000516ee3598ee90b7a0602263c8470b850ed6204899a8233101c883406b8096013c0ed40098b7601ac0048683076a131c08c45bb80d6002434183b5098e13042f68ce3144e438c3f444c7898219842bd8d2318f61eca1dac3b50ca6046608c85ba876b194c0358119001219b42f686b1063e1aac65783f119fa24bc27b85490ab615a43ed435f85460d8414e411980121a0c03587e5023213041af8365882210244bb8c8917da1d721afc06b0232211434c84c6823304641f8806b0fca0024341866106be0d9413482610b26)) (q (ReplayFast.packedGroup 6 0x24f44ce89b9128a2b3c5d682a50492468c34185fd175d24f612c893c928b0cbc4dc8ff2927b34345d448a1806230b20afcd4f1b7a22840af816d1aa122866de88a11a9524e6705843f1abd07ae0ed81eb03b124de00c8c1c8fe32db4835423384661fc249ac32b04ce3fca496d22b1095214634983ce8fb731fc60282e48fb325dc015819d203604621e3c3c705311b3e85d802b04d6061a292c6571a361b3a14cc7db0a4901c613385f5065621443ec86eb05321144038485190a2264a495c2a50bcd246649b82e483d707ac07648fd873e23f23c5c2a522b104661a7878a80e301c408c409f9096224c09e8deb013e3e3441c47e78fce2462485cbd520da092c5e748fd921639223f3c7e71f45046608c802a8fcf09a414088fd12ee1f9c4984919997a126c8a9490b8d0a198c29d890a922b1a1486f81dd06c9242e4438ee691af0e8446b48ff859638f2478c5970b32014c0ce41998a8a066246fc407081e25da1ecc53f034e0e4c1ec8e92918f252408f8b6a917f2d9408f8942916b0a948d348ab9316047c46d48878982348c5dc487999ae12b2439c8db022e212a436cfab13bd1bae1a786ea90c708cc42144639ece118a42ec2e505d208f470c4859869e03fc73a45cb9452172c50f4855967e0ff45b9484d8492311a420c5c1005520fe027826c907716fc15447bf858e0e1a1f7c42f07dd11461a684508f17133475a44ff899600aa10ec5411dcd0506140815706de0d3432786552352087473b83b3076213fc20f81410862033a27fc265137213fc21791fa8ce3025c2a287cf0ce2075a0d1c1a307251cbe12f8265127226e2324c0c31335157e261855f0c9119c608091948b23358c6c18a4c8a231afc613810888530f2c8cc43d98892421a1dac3f115050cf61f88cba8553063401182a9165e002459486770a1a0ed20c6c18d067a10a4011800905523be442083d920c6045c7678009173222ac906873d0ce6152474e8b7487b30aa401183d888530aa40118a05001219dc28689d687b3002449586770a1a242a19ec0090552008c336817b0ced06361ec818d00460aa447f8009155210a419e450b84f244f2214d20d0a923be4557873d15323a74339433d938e0cf443c43d98046063415488ff151a271c08f800920c50f061e08320864b0a042c242a9864a0aa400488730012273c33b42a9864a002454183d90852418c08f8b1d055219da214c9e3211a279a1ecc8df122a446c83143b582aa2b52192c00900460c941da8ef915060fe45b443b5801221ca192c00915063be4192429f822206540e2418d8742063208ec8c9023906360048023053e063477c8b9f127a1cbc0118a19173e40ac45f92310ad10a7e00488c11df20ed414f83d9065647721ecc8c11df210a40c6802307b110a62c885110852218a14fc67106f6142c14f88c10f16143477c87be8437086c72447bf999609644bd429f853e3be45158a211fea44a23c5cef91f9e2e9a338cef9118216442888fcf118d164649a8a0f067a22d2285c32b05460a6c06f885105c10f661ca839f1a56392214fc35b053d0ed6596850d15a90a7e77c88c1076a0f64288850d053e09648ef8cca8853213441d825901021b2c6d843d9a442267a1daca0f0a1a27821adc3710e9d0a7e0c6883f23be0e7c726418d80120634011829f1df2215214fc29f031a008c799893d16c22d7a14fc18d00463ccc50c418d80120d6c3368b8106b6063414f8b1d05531434562429f8a0e140c564418d831a0d6c14f850b076e0aa41da850d0446055c1ce839f20e210a456e80cf1cee10c427d43b595b2263c5a742a98a060ff46e482a90c8248d21adc29f00463ccc48c8f33064a45ac42e8a7a853f0634853829f1e6619b4497429f941e27ec12189ea831b008c336818d02f6002414f418d8a16002433883b506f6002401191df072a055c6aa835b18d2319406f83d903190d6e33688cf04b216443df835b09b22c7c1fc8adc876b142c004867106f63ccc8dd82590e9e0ed2338c66d125e477c799908e8a17142c004878a8a17008c00486710a151e2e77c878a8a1727c442c8a190a163cca428c39514c919c677c89fb13d619c4431478b8f16418a192c587064909362c1824c898b1a0c70140c3898a030a1a8c4a3017909361a8824c908b06dc478429f9df20a7c5af4841973e19dc397c50d1365199629f8aa68cb7112423645638d7214821dac99f1302090c4c6432587fa0fe453d429f927a2d8450c419f98e631d2011c0231d86008c0cf827f8af619847d891110d1631ec35541dd8cc21a1426190df1a461cba0cfc1dd0012067c33b41dd8cb6008c1ba80e99f4644941409135053e03a413f4141864a32fa062c3b11825008e0a080230d0603140ee83651bcd0776062866d118207741e243258762158a062c141018a150c5f080c500461a0c1b24197881210444bb89d10eba2142062c66d018a23041e281570216166a062c141012619b40048b41058219dc46780c51aaa0f1415583751c7d008e0a0865b0cda007c35d8de90a86187433288410046194432a8de7076a065c1928b591842394a420c66d0cb605046f48665003e18742a18be106ca065c8448bee8ccb024c1a58de7082210244cd857f05722a520eece11242505060ee814111821a0c00483651976044483186730cce27621e0c0490781) (ReplayFast.packedGroup 6 0x38d47a384f51c5e12447bd46f387be011c7df416f805e373c38c80d9102205bc71a8e2d09ea3a047178519087a1bca38cc1df005e373c07b8ddf0e32359c06c876702de1c24716819b0a323a0238cc1ff005e062c6ef8dcf01ee02ec3748e2d0ee61c6437847e19fb6462c3b9470393921ffc71a802f1b9e02ec56d849b1bf2282406e81e31bde06e428d821523e2268a35bc4411c6d18c601a817c89c70724719442799da36ca0f6ce3905e238a2069cd8d01a62ec20b6c5891f3500be088802f0cfe38cc49783c506b20d04771402f939200bc4a38e69215500be661802f1f6e1204599402f9f6e38cc017812d026a150424184e308e638c40b691c70e063a3c31884c6839310ec71b416d9b6602ec4e48cc11986359c0e48e2f02c710f41eb84891f2e3632017c5411392330466181631bf238cc7db86e9090611cc6b38db31c6200bc0b68e2f0393125c6b6416d887a0f5c2448f9702f9058e2a080bb02c611cc7198e3102da138c2988e35039237bc28d88a310fe143445384270d6e1fc20b6c9db0d721bfa0b1d2430d22330466181631f4a41aa0b1c4950fc23ab205dc9c9198605740b68df902c6359c7198be503da08b41be83c50982280c3b080bb20d529c616282c9059a389c4e78e1a82c705740b192431b9d041609e8139020a139a0b1c15d0dd204440b68df91c66058c6ef8e9b1f5a36241be83c494d32414150416d94d2373c0b68e3294d329a46b3815d13923972534c1711c65293e21f8e36943f111c71b49c981e2470a4a1c3911c4d24d66268c4b0d3522fe00492208e7f187472d426b93920762055c1a706960e4c4e883ed05722fcc1358fd9015509d67f982751e31061e1338ec3084a061a00ac05b00fa00520b0c1610e7d1b3e8218a28825704ac41787cf0202099c0c3412b917e24d404b85450bea099c85d86cf064204ac8544935880e15f48f448bf917e24d43f848bf8a8a2b444c08ce486270c4c55a8335117e250a4d3c20d077e32dc82e48bf9d9e2e92432c35706ba190c1d7c111067a163a19ac3af06262ad419a8bcb1a0a269a1d7c313156a287c5538bc7166e0ebc1f88a1f117e293c53443af943e22fc53483af166e21945e38a4f88e211ac03f844d15522e1c5b28a1d02223eea47ec44908d521962908bb5225a3f7a290c33511fa2cdc43288bf14d2024c29082a50bea2f1c3308313149e2e1c53883c90d75293e226913b1d9617aa47ec335117e29a4189912307561aea432c8bf149e29a2290c313153222fc5348093075b17d45814335875a1a4c19a87e917690cd65e38521166e0cd45b288bf14d2024c7f58865054a30f4224844d116e2e1a432c24f10c90cd65e38521166e1f9c5da8aa9187a0a9445f8a69066a2f3c47e8b87155f069c55948fd91fa2e92554c8bf14d211242268eed170d148645f8a6901260ebe50f8313154e2ad21d6c8bf14d2024c2f88bc7066a2f3c2908b65075a19841978bb5075e2cdc78c82a52076468a1d7c093065e17c47f5824f05c618e48e58eea875b2e9445f8a6919ce29c459b8ea3170d0cd65d288bf14d21ac42908b65066a2ed433085ed224629c459b8b8712ca2c3219ac8bf14d20ebc358852116ca2f1c04985f1075a2ac40608335161a093c8164aa787760ee40ff830d0f9e44ac7f94aa38d86093c1dc89a5061a0a948f04a95a12a3d8c3e748bf943e1b0c4d2824f15460c3415282c7134e22fc1708acf00fe0b8c59b85f5176a2a547b48b6495470c4c54cc3b915692a561898ab5117e150c547c3bb151b07fc28848fd966e15345e388c59cf618f488248bf92860c4c5ab8ab491630adc17247e78a861fa2189c8b10d260e5453483130fce287c1a1821f1eba4692458c7e706260dcc10f83cf0656269c1ca8a69143e0d0c6a08bc68fcf287c3f383950d7e29a23c8c3710f211f9e1898111116239945b246e38742365a189ca1f072a29a41a1894307420d6445f811711fa2312167c37107421f9a153c61d1c81084e82285e682671ba40c5804d0dd2120c6768f79025604cc209875d242902e6371848b00fa035460c80b9042609441538313059d185e24c86168b97172c50b4a77803647fa45cc02b12ee22e2471c0f70a36238a521c8ab12ad28668e088d08333198434186b30331277650c89dd151a290c6df9119162e29dc58c81550f623f3c5854a8d94ee0eac58c4a77a2323be458b4a4f84ce024a515c24f144339b43394a19a232002458b47b18af61ec401149638ce63be43338b0e91f309ac131802a8edf23e44b1876f14ed038607090d693e72c3458d8603162527c6579820f14f904fe0ed81d7020204fa1dac009076927ae0298d6e93c7024c15f49d9849e05a21dac4c1076a3dba0b4c0091e75059e0b381691ac9273e04985ac927324e421b84451ac108f611e826c938f17f488f86a70a3604224c7cfeb049e45046c585f9237126360d38765130f193c1c949818ca248524a2c5fb159524f68498e928f331e6416746e590960aac438450b8dca142c49946e589821b9449e450b818615042608367128a00ac7d381b7027225dc28549459f4e04b449eca0d09821d1c1f88fa721ea2e742a08367018624f40128ff9084a10ac27d828103fa128c5d48d0d049e09644ce8c81083e31e249eca0d09821d1c1f88fa721ea2e742a083670186198c09c802b1752))) (q (q (ReplayFast.packedGroup 6 0xbc6e780f5008238c424581e303fe01f405d8c4f01aa03646d981331acd016e4e482eb019e126c71c82f5128500ce019805b1ace022471b405b815201047188059091600bc6e78e330ace016c4718dee80b71ba402380590a9201046608cc303e6041c02d8e2f07ba00ac0d784f300ba123202dce33039200ce71980a900b2078c0178dcf017627242b380b91ace011c019821501aa36cc2418a131ef2464c02d40338e1e16c401989c9090600bc6e7805903c602a42b380b91ace3de48c980471426016e0208e3705361d546408d31092e3c4c87b8bcd161100ce0ff802f1b9e01640f180a90ace02e46b386e9031636cc48481d303e6016c0178dcf0152386c0198e630eaa38a205cc03102fa0abc0b940a9805e373c0db81bf084d01660ff80411c6200bc6e78e351c6601642448e2f017202a46b3803102fa1b4462a84f510fd02a60ff8e35008238c402c84891c5e00bc0548e2d09ea026e0178dcf1c6613640ff80411c6202ec6ef818b01ea3db404d8db2817338cc0178a1f1ace02a435b8e2c81530784374409b88d226aa02fc055088603643a6863080b338d44e480590ffe38e202cc0591c6a07f44e48499120e1c6c7148e27008238c42f185f9005e373c7198e2d09b238dc220862713ba2ce42778ade80b338d40fe89c90932241c7138e3303fe0104718802f00b2359c374818b09ea38bc1eb8e3708761ffc38d8e391e260bcc5e68e291036189c30440599c66287c06c802f1b9e00c471a81fd139212644838e3302fa1b4c2d880591b6606fc0418bb700b708f471b40598da61c2c36886c7005e373c01881fd139212644838e27008238c405d8f7919da1ffc30b871b058a06dc71c8f1305d638a407e82b5103a003c4114041805e016c6d980d30082016402f8e2d08f6106a02fc09b036e01641f2849d00be37bc0548e3503ce00bc6e780f700b636cc71980bb0ee61bc4382819b0a3211e422e409b80b636cc06980411392026a02cc05b1b66034c02089c900b2026e23c809a80b302a471a8e331c5e00bc6e7805f1bde03dc02d8db3017606dc3f080591c5902a602d8db308f202a400e9172815302a47168529093e00bc6e7805f1bde03dc02d8db31c6602ec4e48cc11986026c0db87730de21c1405c8df903a211841f68519033607945338dde817300bc6e78e3300be37bc07b80bb0ee61bd406b81fb0e3102a602d80591b65017e02d8db31392125423c805f036e02a202fc9c900b636cc23c849500be02a604d801d08bd017e02d8db300be38d423c84951c66072c6fc845f0ace00bc6e780bb07a20f7c1f28e2d1c5e136421a80a880bf14b40f4405b9c6600bc6e780bb00fe016c6fc81bd1c6a125402f8def0a5a3a0471684d90172377c07a89ab08ce387a05cc52d092a02e4230405f80b637e40de8e35005e373c0df8e3301ee077c38c81fb01ae1bd437d816f1c5a1c3c7408f5100bd035e388849080b7112406b805b05f23ada02dc02f0ece38bc71981271bbe10d402d8e36824f38cc0178dcf017627240bc8075008e38b465d9240816b002444f405b9c5e0f4c0178dcf09b2016c0ff803700ee02ec4e480f5067e38d40f883cd1ef61b3405a8bcd024e252c5fe83451c4e08d41ab43cd89b21d1438e856d0a290cfe6c38eab1fb506f622480d7005e373c01b8e330176272406a81e3037e159c535821508ce1bcc3888e2d184a3f6c0de8e2e85f300bc6e78e33139206f42398e2d09b2127426482f9096a00bc7198fa70cf232641e242f98a3200bc6e780bb09ea14b46ef8def03ca32ca0dec49d095d035e71880d39c66359c4e48495095e00bc6e78031017627246608cc308ce11e423a847308ee36cc716844301a606dc0df81bd1bf237bc3fd901e8113111c71940339c6e00bc6e78037047a386c71c80d71c5201fc0198bb705f20b1401789c91982330c0448849095a0cfc2e38bcd08fe12041e681db1219022617c82c51c3618d44f182c520f232c2019c02f1b9e00dc11e8e1b1c72035c7148033065e0c9c31988d305ea278c7134033805e373c01b823d1c3638e406b8e291392212425680331c5e2f342338e3123f230bc04446339c3600bc6e78037065e0c9c46989e31c4e18cc2c3871721023c4a319ccc1198630245c740d7859a0bc431380d6847b00bc6e780371986014c3198d67052638a43648e3905e2189c06b89dd058a0b2459c8a711c4e08f4898800912211b2624d8cc119861b2423f84811f52272425a46c9893627242574633805e373c01b80bb00ca034c6c684670da21b4c7a3870b0eae38a4029802f1b9e02ec3198e390d921dac7178a5307a200447338cc48d9338e42c990811c621b2471785c31d1d1b261eb8a528c67126c3198d3488370f7c7de8e9083c313d40c5405988f62724636802f1cca2724026847b07be106c6368f7703c201642fa89cd11f21d742cc41e188f61c9205ccfcd20dd015e0f0802f1b9e03d402b81bf006e01f405d89c90dee1bf45608ea90b621c2c3888085024a048c233846909a638b402384151cd20f4471a80b90d9121fe37b8dde8fe300bc0338dce82df00bc6e781b901ee02ec719816f0ee6359c3b3c6f31c5912464e48ac709220bf47144491805e373c07b81df0e12066c28c89c9158e0c2c71c80bb01ba08547198e811c5a00bc6e780f701761c643b985670de2) (ReplayFast.packedGroup 6 0x34ec53041bd937606a40d781bd007907360d7803d035228f42e98a59137606f67fd8f3107e23eec08d81bc839706a451e824f039a29740e585dd0ba6297c52c8ffb1f61073612781af03523e8c52c867914be35544c241cb849e29740e48a5903521ec47d88ffb14bd07267e58a5a837b3b6443441b98a822c1a0d7d11914be23040d7911914bd06be51e851310d206a487a8023049e055c08581af0d1a322489989ba835f245490684c117720d9c773802504763fc426341a98352446452f81af10d206e46aa85bf0cc6150400d8025069a3b9c908920d060a230c1a841b994ae446452f8301147906be52b911914be28f42ed82b2835306a41c28a5e835328f45248a5707f2176c541419f935a17ec4d8419b9a5210e468f41919096255c08d898a831b0024911418b80120c4a0bece131c1a10e46b241799fea28a20b9c1170c3505be0478aa082c74464430800910ae457433b414b92ae262c5218fba8283167c2cb857d126104fe6cc88ca82671b542cc4127828e180c5164107809e04e207bc89323ea20e2047c53d011e22241d386c0811f023c22c80f708ca006c405911281ef03dc347808f08ca132422c880b12ea34fa07bc0f70a7a041c19388890d81041e2f780f70c7212ac29e87ff061614d40d486c081fb030c3d140f781ee1a1429e85ef08ca14b44c3869a81ef03dc07e852d08c903f604780f70a7a17bc22c80fd204a0aec2ae86c081fb1a14870822681ef17bc29e86850d36193429e8531110a12a4255895917fa17bc31c408f824e14f407b888901fa041c19785ef05ca023c3ff863881ef1a3c093853d01ee2224099808f074e033a099c1270a7a3032093c0fd0bde14f4342852d08ae049c099869a824f193c0934133865e04cc22c85ef13720ba48f28095057200aa099c0fd08ae14b41a9812783fa0e4c2558906820f0adc36040fd88ca14f485f85310c9a133c07b8095108103de29e88890bde1a145c788b10d8103d60d385fd234e3c8c152844901af37ec1c940d39bd616f205dcf6d027d02e6108856e816b276415440b194162e2c46040a9809204040e681388113213c41e81470112026e31f8d408113158443040878cae164c2764069849e017e2a2809704d62b3a014c029003a09b202dc97d0b95010604882e4807b016c020803d130619e45a8805f1f0e3b347618b550d222d2c38f8b4e80bf010433c8b5106ee016c5a6870d16aa17fc39f405b80b62d5402086af1d9a010202dc05f00b62a2a02fc37d0081016e4f7804100b60ddc1dc86a3061a18fc3348357169a093c892405b808200f44c185f90b46248c5a8404180b60104526405b93de2d4c004805b16a6002433986c30cce093c5a687b116a600245a786730cce2d3433b803d13062d2c7a18ad9078a067c1ba814080b73be45aa403d80b62d4c01e8a8b165e0e845aa405d83de38aa02dc03d06fa2a2a01ecb4f007a439c4f74057862a0024317403d807a293433c804196a62cbc3ad403d9a0a2d42019c27b20f500c605f82ff115900be0188497005e00cc5348df8805f00c424b80331bf200bc6608cc3007a3a3c02386e907ba05e402084150ed2120408585c321c625c447a81f110ee1bfa020cfa70ec100f60198df900ae00f474d8dde807b015c0178dcf1c6638b426c80411c620f5401e8031092e00cc6fc80bb139238dc74c844100b636cc23483ff0e6a1cec62a85531b0e021c71a8def178a39a437f85ef0732149c242405b81be3ecc0048ae280af00bc6e78e331c5a13640208e3107aa00f401880331bf202ec4e481b700ae05e46ef894701ea119c09286f90e4e38dc22083fe80af00bc7d68dcf1c6638b426c8031008238c405d89c900ea3db4690887d003a36cc2208be308d2214c33f9111111e227c44c8b43244230ca018c0331bf200bc6e780bb00ae016c01881790dd238b47198fad09b238dc33f80b4806338bc6b38a4f005e373c01880411c6238bc05d82fa80b700cc6fc8057008238c471783d7005e373c05d89c91d36359c0188e3302c610f46d98c6100d233b43a287151c5a1c743f684d908ce145c86b818c80af377c0208e311c5e015c2718c6080b30e447af4057805e373c05d87451d52052a019c057008238c40198e2d00b2122c0f1807d005e373c71984d900be359c02d8def00ba146404d906f1b0a3eb435b80bb13fa21f202ece3300ba1d440178dcf008238c402c80331c5a122c26c856707aa02ec4e484870a2a1d6421a874b1c5e113c233894680bb01047188059045e121a02dc0f70372146c37d8e5f1345015e01980571ace38b402c81ff005e02ec71981910ace110c440405780ae377c02c8549008200bc6e7805d01ee37bc0f9805b1b0a3d94601405d80ae377c4e480891c4e0bd402e408980ae377c0448e2905d600cc7168059005e373c05d81f90a3a38bc05487e11c6502a60178dcf036e06fc18b8db281132724178805d94da38e202bc0b105d6010471880331c5a0f540178dcf007a01640f1807d017603d437b894b00ba359c02b8db30152022471440a984620a4c70d82351c4e0b6415e408980b2010471882ed05e2389c71c87030ace38ca02ecea90dae1fc2019c02f1b9e00cc6ef86f71d521b5c02e80671acd01760198ddf00ba010471889c900ae36cc2418f79095a12bc197849b03d9017602c80331bbe)) (q (ReplayFast.packedGroup 6 0x9c2129135082d04060138019004a10ac0fe840b23a602cc88c86530d521aea044c0c5027a1394087827f23da1ba41a7813d0cc6043c0ac91d5099a009c42c83710032009421584a3050207f413f83770202044414e8905190204ec69f808882cf22ec134408983fa1524602815502e2059c04486bf004505c600488bb0a163284287856a82cf2f240b38170828313341a786eb0dda0f0a062c025004e2c0475f8937018a17cc7d88424818b0d3c00c8025018a0dd489e82890dd9031633088df0b260672010c6b10c2a0ecc2f68a41027606f431c8021028205641c24021875629043418365004229042f6831f0d6232bc7e440218c2a29040de83b3027617b418f86b121d2008406280e5079a03bc341815702b21aac1cc9195036900862ad897300410f363418661242e303c1318f0d0b2623c41a58f5e87331ac4341854714350e16253885a86a33674172433f9bd60d7219ad11d0d8646ac4384317a3aa13fc27d4307851a0c1a185c4a509f90c1e185831704320c1c1b680e70637185c360894709f90c5e02e830b8d720d841e74305987e310434d430190e6255a086c10d06ce427427442ff8d8605a20b8cd5702e2377217dc2a50f6509de2098419009a09da17cc1630d7e05a2142c28523d90bce449877b13d10bb61708a6505390b6635f81a88577150c2b681ff03b63eb415ac07f16690ace029877081af069c06b42af96622dfc5dd917d17850a1601285bf126d037e2df80de84f70bb411a8cf88027078c2498012820b102c00b8f15009e04120b4d119004721c40b1802310d600240b486770b22150c63e416982d2093c004882d0552058c83181111f4e2112062c6150189008e4388163050a09ec0114285801219dc87a88670a0e09a204cc08f0a82218c00b840b0131041608284ee84f7093c137c009144109ae1dc86c3061a093c8ec82e284d344640b1888b001209a433b8a2120c6093c088802319920f12134c155165e2232130cf15004508f64c08b9a846332ac349867c82fb24e40be422f86f23822113c0ef1cd1080e29e855e83f70dd422841f1804a17020f4c25f049907360588a2882df07d40a440e98996325a043cbe1078901b612789a680af077c02b911900da03a41f88087081605bc0048ef920c6244c08f8ae482df24448658ae281d3015c88c8087081e102c203834b025602ac130848c8157225c75d40878cc2021c0748b1b16262b4c0b78ec3062645f4577853f015505be569834b0d0e05bc2bf8c89168105be58986870e863aec577819322fa39cc5a48334810f0fc404380e98046098401185930b2a0d2c343866111e1021e043834b0d0e2c6c4bc891115a62c4c23784491a4e432c57183db0986152475c86010625021e1338ec3004607ec58d406d83be01b402b834b0d0e198404381e90b35021e88c80570696198432b85710af615fc0438ae101d2008c7bf8b1b16260c4c4bc8ad31a7e19a40c9917d15de1d0c4888081039a317457140878af617b41ca801f18ee2084127835d022205bc0f6808703e22cbc0fdcb1303f33a2418941ed8d263c6c59c416f849e0c341dc876e80db077c88c8057069607b42bd857d03f2007c0478c7704de05bc6d0806d05220a148d4906f1d7901b603685f30c7212a48a941f983be07b42f990fb0b3e03a62bd861d15c215f488c805704ce09a407481f91c8a0a14375802a83f30a44723800916363bf418940e98c3a2b844ee81f906e203a40f941f99cb60e5400481f3950a0c544bc41eda20e077a0f4c2690405015e88c805681d300244b1405783d2015c522834301d2244481e835915c62bd425640e983d2277402b8b13163629141a18afb01d205445698d1d06b22bbc088868513a21aac03040e993ba0d0c58d8ae30d860d64436824f06ea07b446b8ec301d107b6820852080af00240f4805711ae258a02bc9dd030e2cbc543805712f5061e1338187004507a633c81e903da31da0f4c67903d207b612786c3148e2cbc52241e98cf2007c7d18d9703d2102c0f681f196362bf44898f0515c907b60f6890d122219a42b041ed83da29140d48f05147107b659781e683d3008c522891103cf2d5c54241e1823e40d47dd824f07e2482a0efc1df0cf2079a0efc1e114fa077c1be8b0483cf077c58241e183c228fc4d989d706862bcc1db835907761ccc08881ff13e22c141bb8e09110507864d989dd0776410457f81e10eee220a0f0c3b713e1077e59789b283a307447c381e9140e051c0f08a0b03ce0794506800903be07e20f3c1ed03f6079c7c38a0c83cf19b40f88a0503e627540f08a0b125e079a0fdca0f1df20c6a0fccec3140907ce33b854113aa07a4503851310ae483418285491dba283a0f0c1e503d2281c1f58a0f0cf207820f8c1e9140e3b0c0f241e983d207b6004831a83d307a45078e89028d07a67c38fcf141907960f2831a83cf2df401e41e580123be450783ab0012254c0a381a9013619ca0d7c11106e606ba0f0cb2f1419077e31485fd141e3e1c4f38a0d0aea3cf44ea41d1941e2cbc18d41cd8d4215244db85e4839709643d741c98d3217dc1f641af843e38220d4c1af039606a452f8d551cde26ea0dec6b1086633f42be8f9c835319e452e81cd035206f44ae8ec3039229620dec37d146626ec0e681cb035e00f40de8a5903a246ac43441d199be) (q (ReplayFast.packedGroup 6 0x198c2a1809500c203243978be900b212641b18a2e80b3198c02e8543012a0184064872f1ece0a445a184ad0be2097c257808b1b4a016417240e19afe0012064c05d00c2063c2608543201a198c04a80a3019208fc05e8d9b146d036615785cf15a62c6c577917d162502be0ce80ae80bb02f40518061031e02a404a84c10cc601740708c89047e2fdc6cd90c507d203f436f886309da03640758d2081b308a406c8005065e03a206cce071ae2395472c80d91ca103f602e80a30cc6130404a818f00c202f405480e11b3632245fb83e9047e43142b88a7f020e13b442182950452093c14880e90b1a385c6b28e0d1c26323c6ff40e98d3208a40048005011207b40be815481c308a406482950d3e037c004808881931a0c34382f70dd9017605e80a301921a241b8879100ba1bb2064c0a300c2063c04a84c10cc632246cd86df0191037e68882950c19032603084c109da3ecc34c869301c102f60308265012a02f406f80c902da3eda064c095017a32243318061098208fc06f865301d20a040ac85f70a821bac4a08649031e02a42768bd3019207d407e81ab02821aec2eb8a2305220b920a0c5f71706120c3ed40fd83ea06c41d583a70d821aea074c0bd012a174206fc4c1012a198c05e881f00c2028c0c780a9082e03a427680871742028c054812f0202230406f40e98982025433180bd103e063c20b80a300c2150c074813910b20a440a040e98982025433180bd103e063c20b8cba81c31e4419580e110b902f605e86510dce3e3a05ec42f08621a1434180bd09820184346900d0ca20254452825f0855028e04a9211241a128c05181752422130433183c32279028e90692110946198c77384330d1a2fa2030c0fd014601847688157012a13043318cbb09ce04d434c868d188e03a41248b0081fb028c030920d2422128c0ab818f10de47b41ee8bb9160200ac34c804d008e0ba44828188814701840ab84c11f6e264420681b480c3018405185410b9a12b2051c4c1014613a206fc089077615bc55240c980b20462030c0610982028c4c84061812a028c0c780a90982198c25685f10192482427682a90d1a018464480df003a0fa45c491670ec605c46238fd3072a02240be406182aa01840ef40c9895a17c4051818f0152025443781bd0d0e03244f580fc837b198c41a8c8880c3482403082a91626349c4f98f2281931304345868d0c1a13b402381708147028c2fb85f10959028e0c780a30036007402482e9064243b42c281cf08620cb41d440a3831e02542608663019232240de80a3048a0c92051c1bd012a03246448171031e073c05185850b9a212414e40a3814602540648c89037a160c74b41cf81463e3a0dec0950192028c33180e881b3036422940c9814606d426080c8836b025426084fb09f20f74251914d02da05d63418685017905b626086631912265c4fa80188147063c04a84c10cc60564051805102e206d41f184170056092456780ec8147130405180c98d1a139a051d12d0982198c051874701920f02051c095225a056c0ac80a90cc60d8c0ba813900920ba46388be10a8214ec1ca82a908c602247008d5d1bee381c6d48e05014605b207ec0fd000906d61b186ec831f17d46498095130232242be84c11d72109402540a9812a13043318f390152055c766837906de1a241228bb881533c2479c83770151043e16c81d081530254331810f07c6322465584c106ce03b4097837d0e1a19f401586910482092412382e305ce46a417e80a902b62af2076c0190271037e2c28bf70193006c42640a3993a2e245ff40958192028c1a6834b098203b404a8ed11f6e0dd40c784e701be1a641e082931231025607680c9069a025409b8a36833b001454040fd8be20cbc0b8885e812b03b41a7834d0696025409c40ed99760326064834d069e03b401583dd2422101432a86ab00fe0fc41a080fd027206740da800911822a0c85241b588e20bcc48b40fd8a8603241a6834f01da00ac20283dd24223db432a86ab098213ec3a0836b05420b7c47240ed869a0d3c07680fd095903b61a6834b064617c41a780fd065e03b207ec4c10a8203f2076cd8105c903261a6834b0129028e1a6834b0146025606484c10bee025418e804f0641032600e84c106ce1a642a189eb02a632ec38383c0815f00145d140a381da02bc05185f1069a1a645dc86550ca612ca051c0af0caa03b4329834b115e08a44d780a3241a36744aa8298815f1954076865306960e84057920f115e086c0648d9d078d02be1d0834d069e00ac1a5865509821a645dc81b512d607dc09c8ead06d20f9c0f780af185106d61a682210caa08641d0834f00561964260866314ce0e7422d919a81db25dc32a86930d22198c3fd8693069a2ee4348834b045206d40e781ef01d906d6349834d177208a4348834b0982210c1f381b503de320c076c22d01da02fc1a841b5968a27148a2419d89822c9411841719eda378c03a414182b20d3c26091d50e8e139c3468c89084a16e459c84ac821f3ce45f040c58d86058a044cca117d900660448159003247542128b5b018a0a4c1488140818b1094062810186e22162062cced004e0064012842b03fa05648ea84a3084a0224062813d0202043c48a8a410179043e01291d323da17dc17283030d81040600c8027004a10ac6c881010032) (ReplayFast.packedGroup 6 0x39b40b1407982c60edc04c807d00f62a9c03c409d87fa11aa03dc3b700f501f604c809d119a058c1db88b300fa224c0958839045220ac44f813d078a408a03ec07d114e027446688b31196113405287e7113e2f6c0108a18814b026404e88211199026603e8099112604fc05280f708d90296049807d013204fc465809d119a058c0b486e5014a1b0c80388bd049e3e8c18940999196212c0b180990126439c0b4409982c6027446680a9117a17bc41c81e1113e0264664811105f102a6465884b02c615d412c80a5012620e482c835d0b1e227c0888aec814b212c0b18f2d02d102764658163014a22f404e80a9109624b418a81cb1b9620e40498022813b029404e40a98152044446580a5117a18940568deb02ce2bb47a140ad954e058a054c16311960be41ac863f075602d2052c163015a0294095883901520d7412785f5134e22ca05ac77f11a102a60958111037237aa052c0ad119601f409f8f1d0179028e062816880fb028c1e2889f00fa008c0b180b5107240f432290488147028c468807d0046029404788cd07920164054884a814b01f401183b701b20294588807a81b301f41a58022814b029445e8661014635ac46840a582c60edc2c3807902c614f405284c30f3e016442540a58b0e058c05280b502d20cd417c824f125a0326088805e816b028c1e488d0814b028c4688deb07560be2051c1630146233405a88bd014a20e40e5884b119603242fb80d9113e37ac81a8fbb0b121c7a06cc0c901461a740b180b5117a233405288390396212c34283b70d76194a064c0b50139029603e8023016a22f4051869d02c60edc35d88cb1a1201e42ba80a51256263205ac0b511963a2405ecec3062502d605188cd015b341442540a9876e022477940a380fa008c1db808f1126028c45980a91096024c41c80f7011242dc0e381931bd614ec26190db0a6d02a6051869d003e2082051c07d0046023c04ec163076e01e203ec16300fa2d5c41c407d80fa14ec547816280fb058c03e808b8a7e2a3a03ec89f02c60d0c81e883880f721ec04483ba80f3224c45e88cb00f2227c86683fd1fd620e47dd824f125a04442358f69027e01fc29f81a103d6076c50e8f7505d901e645e88cb0aea016449683af06b901de03f8f68801b27a4475808112ad002e00084db097e12f46454001800201dc00587eb001a0024022880d0f4e090c06c407780023164406800d001200040a392210f4e01dc3c98f0501b101de0068009000201dc79d824f0fea418a000c00d0002002c597882480170034005863b0ac1002e03e807b0bd5000600680090ac219dc333837f00160eac000400b8cda1cf438081dd21490006045800107620b0c0128dc08003299404e800d0ac2199c1bf83b1057e1db40008eb709421722000c2c500160004056807900fa37b46f8825d04e502767a5808b801a00246f9800d001201f403d8d851b82475475b8e4280ef01dc0068b2f01161eec1ca900b0f89022e1d08077816a003459783ab0fad0036054809d01461de43d680770116045c00640a3815202f404580a300f201dc1c081c5022208c2054c0c90152022c62987a4819301dc03d8c5f01460324629808a81bf41640ef408b811602743c380a90f0a028c33c8cd30f2902a60518f87015102f6045809d00f201dc3c387ad18ba1f2a054c0bd015202bc64887fc81b301643f740bd8152022c03c807d017a1e74291878c817b02a403c807d017a314c054809d00f201f429187cc81530364054809d01be1f5c629881481bf3e1c05140d9813a022c3c380a90f3a1e3c769877519be028a054c08b01be038405480e901b22032074cc5b18a61e22054c0e101d2028c04580a900f201dc4078ce50a761e3c01e8c5d03a103a6051808b01d21ad455b40e99d9a028a070c0df013a316c3e440df8146022c054809d00fa01ec29e90ff01be1f4465287d281bf14f404580a9014643fc06f808b1599037e04580d90f26314c40640d980fa01ec65240a381161e6c04e87d518a6204a045d1190146200c04587ab00f201f461c80590fe5028e88c80a30f860f24413808b0f5602743ea87b91026237476981110f0604c447787c681474464051408ba2321ee404582c50125032633c880e817b01644028c390fed02d603c807b0f7a0cc43d640af80b200f2054d01b08a9028e80587b8813b0df43dc83950117402c3e14045808a022c04e8009150502761f88fb6811702d41da80458012022c91081d11df20112045c0090cee022c2c380958a1a0552045c8bf03a1011684689fa80530574045809501461d3c19c91df008a027430886130051028e374872c80530114140802904da25dc2c1839f06de033c4d48ad714223ebc32e409da26a0a0c136409581160ce491d408b8672022c150836d04f20a8c3a78095197a20fc04e409581160ce4150906707420db431184a70615022e0ae808b14223212045c15d06720c1c14d405780ae277a030c91715120834595405d93da0e5c22d4059814601840c780a9012a130433180bd00ba01640458bf71b362fa49048371074202bc35c8cea81171a241b8879114221bb202cc0bd00c2063c05480950982198c064829100b2366c345868901c2037a02cc0c900c202a40c780bd00ba0a4402c86870d161a24341868501be002400283130c7209d406c405980ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc0f240e18012018c6f480d701b309841278ef904de278206bcde900b2002433b8ef9012a1434022c1df008a25ea04acb9f008a267a031c0090cee00840318095007a141c0aa40958042002433b8ef90a06143453d40638042002433b809500b2008434185610982034c33381d100c62e5c1d581a91aa61afc34c910080c71ac434183b500c60aa2069c663047e0acc41f84ea818303044fc82c516d6024c06940c1924203041cd8b6b13f2034e8738a50818b27e4133824f018a034c49040c5807a03147678a92818b0e8416780c481a71b0c0498a50818b007c49080c195263b3c01e40bd8b0e015a000c0011f0902de00086ee816b000464540ad80021b12054c0010b55029e00085ae814b0ee454240a383fa3d5a04fc3fb1f7502667c38054810b00840aa407d80b22d1a03dca9f1a0a265203cc0550756274c51d8dbf1f0e2bbc0aa80091f9e1ec45754077a07a2d1a033c3a100ab2bc488c8b9511820154454850f16f5015602a8ed9172901562868b7a806f0b241668e208027004c16582cd19a9004e65482c9195900466da85550596388a007c16b001e078c0df8cf1006e053c03b877c801f019c36985b103c606fc0428cf1006e053c007870b0da20154245858100f204a2007c0010026078c0df80d500ce1b5c38982150da616c404288110db21c8438586d119e200dc0a7807b024604a4008800f01f603e426d8a91222a11a41dc82c9061e17a4667848f0a9e3d3c138807d013219d42f085b6813318ec33385e10b6901f62ef85790cee19ac323407b83c606fc03386d30b62021438586d119e200dc0a7805500f30ee400080d5037e00dc166830f00f20d5c46c8115068a11ac1fa86bc80f3049409480f906ad004e00081e3037e019c01b814f044a015400983b880ef0c3c1dc4023929a25242fe894e802b00cc46680231126232c03e88d11a1218b400a844908d611b46528f230bca0fc416488bd0ae247a442540158066008c03e88d11a12005403b84c30a760f6c29b85490d4201ec86f810d00b2065c49640778046224c00a813f08d60fc42368059225a03da019c023112622cc465807711a200cc4538a19118900ce01988bd002a01e443d81630a76130c211879f109501de00a807910f6016461a80771096232c011801500f221ec0b1807f01ee158c2a1822102d219bc0eb40778066005402c884b119622f403c887b02c610741cd86e48067005403c887b00ee016401940778bda131400f40339072212c0118893119600cc2bb831317661cb2019c023119617b403c887b0d720054907813f0fca1792011c015119601e443d802311a200cc35c855100ee22f459083130aee180c11e86e50bcd01de0b1801500f221ec019855102d20d0c2f786b90a82232c2ba80771cfe43e4827884b049e0ccc7f940779196058c00a807910f600cc2a88169068620e4068884b0d86108c199824f114e0bec079403380462334684862902ce008c6848015119601e443d840b006604ac44a8093194e1b944e785d506e20a9a019c0150a820412011c01521ea01e443d80150a82198c4b688bd0046058c42588cb02ce1e82011c07910f600543598d48802b232c019884b0132119c0b18023107204f46f58077113e0d74127892d04a2095c2f98fb104d20f1418990491d1602dc25f88a7002a233404789f717c6375a019c163004637ac81f80990bee01e443d88cb013e22f4195841f05c60a948d185f900664504684409f8132119c0118deb107201dc44f88b302c61e042c380011f760d7481e83d5007e191411b834720921404200409982c6008c6f5903f02c6008c6f5889f1f7602644258893113e0fc41fe8f7f11790266449802310720b1404086cb01a5008e0b18023012605a41a188cb1a82212a011c07910f601dc04c812b027e2dc429f89d113260a940518023034e10a204cc099012e151403b84490a5619c40ff88b3078a15ba04cc099119a22f4162807900ee112444f88cb02c6224c09f83fd0a7e027c05188b70045028e03b8449127a058a04fc575036e112415285e301ae05a4156858f08e2096c3a9862c813322f403c887b066601dc224889f1196263c4498545012e3fcc053852a80ef01dc15280991196027c46680a3104202a2051c099013e233403b82a5113e232c054807910f61ae44598b710256229c44989651115027e03b82a50132232c61e9159017a22f203bc07910f6026444f809f049e028c45e832b01e60b8403b8892814701e443d89930131027e04c809f00f2264c43d409f80f221ec04c88bd0656232c44f81631fd6224c1ae8f191bd5026646581631096026405186e50596027a051c8cb113e028c052892d0bd619042bb831322220f148c040a582c6029417f40a382c6093c04f824f014502a661e88bc8133212c4658099049e02a437282d28153093c052c163013f024c19f409982c6212c465807910f6026404986e5013e107445e8199014a34242f440a580f221ec0b188cb1096024c372841d117a066400f409f88da224a04cc84b1bd604f406980a50132027c05080e30182007422f8dcd058e374a04ccdeb015211ec04c920b12590296069884b014a02a423e847b05a6232c81b892c815304f46f583c51bb1029609e8deb013e028405f80c10036007415e845f1ba102661ae816280fb01e41d0887a80f7) (ReplayFast.packedGroup 6 0x33460080db800e2fc432f86630d2a02345ee80ff232e33dc5ec82e917ce0b346198016819b2fd40bb88ed1801032e0048abe817b002400a4013800e004c60f8c17058e306a018c031000e0d7a052ccb916d501be00b866301d22242029c6970d1e1a5400b80a516b6014401ac08d126900c601a805316b600c4143865f0c961714004831300de126c40b406f923e334201ac017006a301c034c0a500d100d601a801700cb11142208c00806b005c5fc80a51a3100c60188bf51a02014c01a8d0f16b6340c03285a10b4a344c24d83090c3d0196680805316b6340c21f800719d2036c34b86610d1e198c34a8065198a0f7c68388a123f20c143a490910db605740374065800e33a406d8d0108e601947608d06806b001c15040318062001c34b86610d1e197c331869519d22fd468982f1006a0a84687823b0c4e111416d82c5107e0c1468584d924760632018c0bd07e22fd40188016817b001c6c982a080cb34042418c2280630194018819a814b111c86940699a3200ce2228d38806300c468b8bfa806310dc21f8bf8800f001c0ad864d2451001e003864b006603340184033800e0a04003864b0a3a1712003c0070cc2197c002803306e2343a019c65f000e19840028d0f0cbe001c0048d15175a2afc76983750029001e019800700d2197c19382970a3a343c681802f0b52062a019c00700d20a5c327915a800f01a432f80a5067200241898033017a333460380070196056c6358165120a327a003c327065e147469485b3000e350a05ec339014a01a432f8009062600cc19380bd17d6037c28e80cb02b6315c48281651919037e1978007123d02f619c865f00120c4c193832f0b52169c05e815b0a3a001c69640bd8cbe002418985a70b520ce419d832f01be02f40038c0a81bf34b43ff8fc4817b0ce419780bd000e31ba05ec0a50cbe0024019832702ca02f465181ef0a3902f619d864d0ffe13e2058c0510ed10296034864f227901a6146828b1a162fd46878447002d015e2828828802f005c1bb867f002f00244ef806913ba02c400b805702aa2c6c0ef8b131a4e3c7a00bc0a5122214fc02b81551636077c03489dd002e03d45894017814a244400b8a85151e291202bc017150a02f42fa805704d6291205ec97900d2277400b8d051509015e2c38056816301a44ee80a51222005c54280b1025634144bc40b180d2005c54289dd014a24440ef80b112f207cc12c8ef306ba0b540ff811100fe3f32058c0a51222005c5538a84814b029400b81e6814b29141d5806913ba2c6c05285fd162502965898069002e2a1452280bd03be2c6c05889dd0fc6468c79180a50d4e1a8c1dd8319091618fc100872b04aa0d5a058c017150a01a44ee81cb00af0eac02b401793be02c4488812312f2005c57180df0b0e047c35f81291489005e091897913be0e54522812513be0e54522812312f202c4488801715a602040a78d2708d9053e58989df072a29141a1812312f214ec26183590dba04447924017a12a005a094c39b00ad048e4ef80b112220e545229077024502c60588395148902c603489dd13be02c44bc8129162605061a183590dba1b0c0888193049e10b41898fb122221a642f99186825304944bc40b193be0d0c03483590d860444127805f0959021676189930f160c4a034c0b1072a02145428afb025224440348aef11d22c6a094c0b1012601a45778afb150a277c058804d02aa2c6c2a68129154e349a094c06915de2f6c09140b1825225e41ad8afb150a2474058813f8042007a058c12912f2055405889de8253277c5228129024b3cb40ef406993be01a4092809300d225e409f81df04b2376a09fc1250a7e1fa2092c1250253161c0108056824b2444034897903be41648018ae280d3277c03481250a7e1fa40aa80b1962629142f886c3049e0cbc82382e3062627cc058412580d224445228343207a2b8c5ab8423150901a6589804d03be01a41a583d880d301340ef806915a62444866812380b22b8a034c08f148a277c1a1805915c61afc81e86c3022201a4488410d828e00247c388c7028e002435f83ab14dd041e0e889a5035103a628380e8820b1b0c53740fd94c609644de40119b6a00447c18db881f7075c1a481da81f3262413b40f78e363982075c57d217617d447c802b13d6167a026c04d0bea07f46d08d45065e099c15b82e90932363c676404d8cc242ec2fa834b0d0e23c42be86571b420cbc13382e9009a21040ac84f881c707444758ecf139503862868501168d03661f890ca81af064c44d40b1854a092a04ac00922322a4a031cdbf1f45011629282630499002606b805900123be40318045012a09841278a2103c9011603180d700b2002433b8ef90a1a011403180d700120362031c3a101ae016403180090cee038405881d10a1a26fc735895081c3002406b80e114560982070c68301ae016426080090cee15843338ef901a605542868513077a3b440fd883a81af038c06b8ec3001219dc6f485610c7e18ec336892f01c205ea071c0e31bd21584333863f0c76002433b866d0a5e1cdc070c15501c203a6286803c81c7061c06bc0090cee19b407180d7119d038e0318009044619da06bc0090cee035c7358baa81c32bdc2c540d7801219dc77c866d07422e02031c0090cee018c6f4805901ae098412780e10a1a)) (q (ReplayFast.packedGroup 6 0x534332416d82da024c531417f917a046c02c8b5c82fb2ab44d083b9142e05de71d86c282eb0d0c03386c282e30e84556416d942e2eec0b5d0e7134105a60ad8a63077607fc50b86bf04d605a4088917e82b7024c1dd8a1703fe056c0b58169105d05ae5dd8b310d4a3ed431e81111cf63e240034169973a285c0c98167000e069c0848a6282cf15348d8910482cb085c0034163942e058635f8a6282b715246188f9880af039c02b8007034e05561e5882e80af015c5ae4151876e1a745dd8e8906263d8417788bc829f0eac531414580122dba022c34b0d0e011475c41299c9e392c28d8df481931b0c35f824f0191000e00187d8824b000c443412380063d9a07fc0030ec903e6001897081eb000c3b840e9800625b2073c00319cd038600189c081b7000c53c40d98006371a066c0030ff502ee0018d4c816f000c69f40b1800625ba055c0031a4502660018f58811b000c11f407d8006197203dc93b1afa3b7c5314079945a0d0c53a4077828e285c8428c3c80eb29cc0d48a3513ca2582037c53d000d019e3df83b880c7000c8068770800f44640034055881210444bb401f83ae0e2c17240138bfa051a007c5d3002d001e004801f002e004c0038b7f172217640078b2707f23d0c5c64013801e2c9c0038b7f07f2093c00985f1065e450c174401f971a001c5bf8013001e2c9c7f5807c802728040078b27000e2dfc4ca825906ae0d7432181110b1e0fc41fe8cbb168d001e5c6801304ce17d4003800f003e2e443f383550ebd007e0098ec30626099c2fa85fb04960a94171830d208218ac2e980788027001c5008995003e29540098b9102822e3200fc3ab072a004c5c88055171a17f44ca9115153d004e0038093000e004c1898a41003d004e4ca8a550042004a007c00700c61a740378b91001e007c5bf400f800601bc5c885ef000e151403386b90d36003c4ca809706663d32033c06714aa2a7c003800f132a2a54500400f80ce003c52a4067800e01bc5c8807516fe019c5c68077012618dc11c8ff280ef000c003806f172201d45bf8093002e173c189835503d20cbc78c83e1216a35cc4cd841880eb04ac049406f800e01bc5bf812b0be645b403b840700ea25d487180aa80eb2e344ca8a5500f601d47d8407b885a0c4a03bc063171a17f4003806f16fe45b4095899500ee15c432c857d0afe02ac7588a5480ef01bc8838b7e80eb093c03a406f80c601dc4ca807b00de295203dc0770126001a03bc007012e17dc03b82e5061a0cac1dc8a9e80ef018c15291a7171901d63618a0080df1f745c64069843241fa031c06300d22e42031c06f00c601e403a8b7f0bb21ed4500407580de0544003406f80f22de40348b9101c201545a3800716fa2dfc095819900f501a60018055000e15145c140678006339c003406580623eea029cd75002d011e06c90c680630fec00b4007800e19e40184007800e011c02980091d9e24a2031c059132900ce12c88648063018c0188007153a3b3c49340318066001c018804780122a7a018c007006200cc51888fb13860d0c35f903d0222045c0238094806700cc4708ecf00c500ce01880631d9e019449488f30066246c1dd86bf235e07fc088822f106100ce02c803311a901960318065190e143400b406580c63b3c03c80991252143489c406383a2001c01881a9152e2d5c492405380122de2023c875070208c2018c031124a001c47d800912520eec1078ed9106100ce0038d0511f500c601883ab00aa001c0048033008e014c4b38a9b000e17f4351863f207a016404a405380623b3c1d5805516ee1fe42fe83bb223e0ee4105820106221a9c24580b6808f001c4e180359d9e0742019c00722322a7c88b8b788063002488c8b90800f0df40048007140224a41ca8a550686016403b4007872a001c189899514aa0e84009c05519b62e32007cf2d1401001e0038b91132a0e5452a8a01001e3cb45bf400f80c62952003c067132a1894500800716fe2e3446b81f8800f0964361839514a9001644a857d0afe10440554003800e00cc001800f0cc2192c32f801300620012009c033001e289400986970d1e1a5401a4031851e170a009c003001e1984325865f000e34e400285c3051e342a003c031000700cc1ba8013001200cc00780070d2e197c33182951eda02ec6f58053051e2ba40014013801200cc00780070cbe198c34a80e7030a0a540bf80751eda006c02382e900060644763801280071a5400382e90d2e1984347865f126a30dc61d8c430006162416689a080a7003c3318183027900ce00780171a1e00cc680804716b6340c21d8d0a8067343c00b84411a1500c60038dc2801f00c4326800f002e00cc21e806509f6111c0294065811a198c32f83c509ea31140bb8d02806700c40198bdf01b602345ee817717e900ce00b814500662fe40328c06806700c433086630c9a023427d80b117b900c6600800f000e19843318031006633d468c841311ce0f7427a846718562f044c48c67189203a465a40338066005a018cd25002e10fc69c400f8c9a13dc066801700d203fc07a80cd0062189400386610cc6104c24183dd08ce2f044c480f920aa01bc6158c491dea003c175867b193503fe00b80cd000e33d42238cfa81eb34dc00b80cd088e34f2074c2cd02c1033632680cd09f1037e0048806819b) (q (ReplayFast.packedGroup 6 0x5366ea81ef029a0134360805901de251c00b8413170905360f7814301de08ac56d814d18fe39c478c8760829b17c435886388287147c05e810d86e200a205dc1a5000d005600a80590175005600a817303cd02ee0a3810d037a079400a814d03e6079c81e834102f6093c1208143000e077c80989a70176064c0e4410d83ca043400a814d03ce07cc0a3817b2196416412783f1003e31dc88881e1046244520a6c14d037a05b4049819682db00540f383b902ee051a0a6c14d028e00540f38197154605b20a6c143000e0d2c00a81e7028e2a9c0a6414383ca00540f3814302e706f40b98093028e05d40cb41d39c760ee20b9c01503ce05cc0ef414383be00540f3814302e73b3c0f94143821a050c28c8225028e3b540c9801503ce04340a18225154e0eec7da820d03fe04440b981d309b2450a12fcec304a109761ba80bc801300244ff40a58012029200fc009003d01d6004807480f3002403c4077801201da062c009018903f600480fc81830024060414180120502042c0090109038e00480e2801b0024006425b80120c020cfc009033d008e004802280c300240304179801205e2044c0090111049e0048126829700240a5425780121b3a128c00906250936004890a84930024842424780122152122c0091031090e00488aa84830024463423f8012410a11ec009142908ee0048d78847300247eb4237801237aa118c009106d08be0049246844b0024825422380121eda110c0090f2d087600487a88437002451a421980122a9210bc00916450856004897e841f00244f4420d80122cea105c0091511081e0048b3c8407002459542018012245a0fcc009126507de004894c83eb002446d41f3801225220f6c009139507ae00489bc83d300244fc41e780122aea0f2c00916d507860048bd083bf00245d441dd8012262a0e7c0091361072e004899c837f00244b441bd801226b20dcc009136906de0048bac836b002456141af80122f5a0d5c009167d06860048a74833b00245d7419b80122dca0cbc00914dd06460048a4a831f00244b0418d801229ca0c5c00914a1062600487c0830f00245164185801224020c1c00911ed05fe004894e82fb00244ab414380122f52082c00911d503fe0048920802b00240828b6b00120e545378015129241dc0a34015828e00240a180ff175204345ea904b072a29bc35f80c902222cec2b68569057607fc922817f002905ee0048b6b206a25220a1c395001204140a1817b028d050e0048a6f028603fc06481468287002407f81050a7e2dac5378b3b0286087c0a3817d00fe11c47b483f1218e007a0bed09503b5050e004810516d629bc00a81ad028d041602c80ff8012051c4d680ff003e09641ca810481ff00245d48143072a29bc0a3834302fa1ae43f385ed16d603fc0038efb06b206bc00a417f86e638220bec009021a2f545e888d720820c4a0a1c009072a051c0a1817b918e1afc5374143872a43d40048949135a29bc59d80811e420fc40a18cbb053e001a0b9c009021a2ea45ea904b0ad10436004810d07422aea0b8c5cf002d04361d5800917520024537814702e225240b98009021a05ec02c89ac82f700240b88949222e00845e8410d8012051c5378343003e04348d089ac82e741dc5b5410d82e20164086417180120e8455d83ab001229bc1c1814702da00240a38aa30d8626b40108259003d05b60048a6f17a234141dd89ad03fe09ac34c851082d700244d889ad0bfa26d2009c009145a004c0e641698ab6001a0b0c9cd000d056e261800680fb1a1c1a5807c82a34734003414d962202ea0a4c1fb1ebd035e224808b8a62001a03dc31107710176056872880af0fdc00b401f80ae005403d8b9d029a2ab45e1805d003e3e6400b850f0ad1017650b8057002a022c06b40578292022c5318a170686054402b893b00ba015c045821d028505460a68aad00f605441cf8e4882a301ec5e18f99173a05ec2b44149829a2ab41b98157002e01ec5ce808b14c62f0c0a880071cea0e7c0a48e4916ba05ec4b2895b1d162cc449d81110a8a2ae20a8c08b14c6285c1a1805712760174342853b0249022e0a6808a829f081c0b9414d80f6053449d8151178505360a6807b02b62f0a0a6c3b7029a35f41dd414d80f6298c1db8bc302d205f206bc93b022e058203dc07b002a2e740a68ed3155901ee06b8ed1029a35f449d80d700f62cc45ce8aad142e016469989a11b2a058c419846e81af285c5ae80d71276047c35f814e81af2d7403d8b31173a015c00380c392ca005a058c69904d501ee03d80570a7a035c261820321be030c1b382851b8a3fbc058843281af2d740a680571afa24ec29e8a1701ae3fb203dc3ab00f5058e778905c80f7001c0a68a1714c6058c49d8d7d00f63a140888fa716b9058e5318a17177603240b5414d876e05c2045c3951559017681e8b5c80af007c5568a170a7e015c1e48a8f14c5015e5e1805d00ae298a02ec01f02b62ab202bc01f155a022c50b401f82da007c02b805d043e1f3c088816280bb298c50b817f0d7d015e29f80e9178617dc04b8b9d034e243c4178057043e22f200fc53f142e2cc40a684c9003e298c0d38c9512be01748b9401f843e14fc195837b227e042400f819300fe196c29b414d8992005450b805916ba046c0b0853f034e32544af839713da) (ReplayFast.packedGroup 6 0x153434c80af035208640e88107077209ac36182c70395026634c80af0a8a008404c820f0322082c1038d0504d6085204cc02102de150c0b3809901861a640578543031607a413580948133033c098809882df1a640578219035207440db8d0504d6072a0b6c54302ce15140d5815583362e04098c0571f3d04a673d801482473a2400a40058cb20012073c1df2001038668281dc819f072406088ce815f01a4049409981820772034c3ab015e0264073822d00d21aea04cc03d015e059c0b98263015e059c35d8099015e059c0b98687019e0ae416e838f03ae07640f78123047a0694094816f02da0382091c12322e6117c0b080e196da04c475340cf82e62aca057c03d02ee007c00a8575019e03840578207089a0d2c8788392819f02bc073822d019e1aea070c197015e00542fe8177003e46e455940af832605540708203015e0052070c0e102aa0cac0cb8265036e05dc00f8f19116a0052070c15504ca1aec0708241040505560aa8241832609020aac05904ca064c0cb826102aa039a130c54d04c109960c98197045a0904101854d00b2098676a82168483065c00a844d0a4602be76280ae832f065c0d58177003e09041308167029a01640d2824711f9098e1cb89ed02eb05340ba800684c3065c00a81ab089a05dc00f81ab08d60164123424182e6064c0cb801500b206ac762819a832f039c1168155872a1aea067c15501cd01a62a2809700d205cc417839713da22740678197047905de76181770756013400a812b04a208c477f8efd035505de1d5804d072a1a1c0b386bb181d05d60ba8177019d08f60b98167034d08b607086b5007908ae08d81a9044f141480042258326069a0e3cedf038e0836106818e842300c400f420d810206420f9c187023e05fa0f3c6dd002906ee2ba858f1e8604f41224179803e15d42c78d4101f905c6686801482b7056c0af84e8813709440b8801e8027004c04d4147829a022a09dcecf020900d601a810480b704140208165041e051c02d813b02d205e209dc0a703d60654762813a82f3029c0b2820f1d86007c0a68179089211ac1f8823d02be139a0bcd0050345016e0a3804100420734128915902f20a94314862d075a016a0b2c041074201040f381bb02c907c60a68169000d06ee0f681d10082008405381eb020a48f40ca811118a2016403f823706ea33bc0dd41e78082029c07180e900de0e940d840fb81f6041200bc421002d079621c801683c30fcc00b41df8a12005a0e4c501002d06f628c8564836314640d841b38a3206ca003c533000d069e29a8006834b14dc00341a38a72001a0cbc457000d05ee22c800682ef156400341758aba001a0b9c1a7000d05be267800682db134400341678a7e001a0afc53b000d05362648006810b0df404240ed803627aa028c05101d9031633c80c482533a4c2b240a78756010600a8187029a07340a180410c0e18140f682c5044607441dd83b90422081405340418252007c0c38041000e057c0f580150d463c8c31f86a70a360e220afc14d007a0732020c015029a0734094801f030e00f40f58f230d461124353863f0a9201041c4414d802e061c094801f002a176467f413d8bb2005a09dc05903d104a67618187024b03e400a411d99c22be207dcecf03d903e6744825081eb03d400983a1039a34140f640f5858a092400a81cd03d6026c07c81ed2346007c2f980f481f3074435980f90d021524497856881f3468c00f80170c5217548ab40f5862a179c2b88798813707ac00a818701361a8a072c1251dcd03661b880a38c1600a405e409f8f3e007a01bc13b006e36dc1638dba806f00dc47f406ba1be001a031c3f9002d008633c83ab0042007c03583b100c62aac04f40638042007c03182511aee005a035c3b30042007c00a806304a20ec4360801700b201aa04fc21503223cb4107406b81be173c7a1406380d6018c04f80a307460e6c358860f2432240c7ab8d530252047434c88c9017a185c7c880e51ffa03ec06c84f502be1d0409e40d98e82104c404406b86fa018e358860f013e48647c5860f013e354c34c89031eae1a0c11380d9029a0a7433c84f1049e005407a806300d603e20a6c361025104ee7108daf05923892094c09f12063d5c91d80d997123e4204fc0a30c2a04ea047c20f04b20852020c193239900f602c809f0be243541d58143049e023c04f8015009a03e4020825101b2064c0d38007007a3b1410181ab0c06480206cc01507260d047448357030d01060a1808f049e005402680f9013e2abc04f8143011e093c00a804d01f204a42f88007029a064c0b780d900820c3401e8ec50772082a01ec03d02ce066a0a6c09f156504a61a981a281f3007c0308feb01dd0366343884703e203e2047c09f0d0e023c78c863701b1023e0478016813f0cbc04f40ef829a00f204fc01507220a94026801f013e001c8d18c3d0bf2112459c8e92813f027c026801f002e00541c885191332016406f84131e86173c128828101de0dd405e83c5096e05b2077c30302523e4416b409f802e0e44077882f011f023c0038143009a016400f817303a200f4004809e82e7007c8cf814d812a3b3c07f406180c20eec10540ef865e07bc0a1814d01de08b20a6c375029905b610b820f235e080a0a6c1ef028603bc115814d1b120c6c1818f191711)))) (q (q (ReplayFast.packedGroup 6 0xc54155801f05a205040fc404583a23cb40e54043801e18a201cc78b04a100de01b8019006e063c010818d0742341410d4037875606440108015031a00dc12891590bf63f2c152862d1fba0c3400f8267218e0ad417040378042063400a8ec3003e00dc01c803d827a3d0a01cc3f107fa01ac0c5403780c644ea019c11102b500be2fa8cae800f06948b98006805b053475c4027807a006e0018027002a01a4019801b02fe06d4767819c8037006c00f80690b4217f43bf8f230c7e1a9c077848b005a0eec1dc831103c6022406e828101520dd4017402d805a0612019c0270036005400f82510ae6251474485f7048d00b681e8040804f006c00f8069014e000c11f80650289006e020802d09a6009c026801a805b01a400a8033005a05fa019c047002a066c016ce8904bd009e00a804501f1006e0cd81af002a01a40bf81b50bea0d2c022825122b20a94867819c8033024c1a580190006009c12b82370042055c1ba801b1cea0492013c395004e00ae0fa81bf1d9e072a013c3ab06960044013913d05020944015913d05020944016812302fd00b689e828104a200547448ecf036900ae091819c804f02f40138219029e07e2013c003017a009c1138094804f022405e8163235e03fa00cc3ab072a00643128011002a009c6b4801f005617e489a823080570d741ac863f04260b1c3bf83b90369009e0018d05045d00661d5862502d60062012c0571e41007610b811f0401006e0f9819a80330054008800303ba090c00c825103ea08741c1903d1f760d741258345068e00fc78e839507aa06fc056872904f60ee200cc0030022090c0ee834b050244f407380bc802f15240d34011872a038a002c02104b203d2001d1190056000c00290f5241a48441b984a300223a3489a83a10c4217b435c83390dc601cc91d4011800a483490884a300062f840af83a1073e06f2002c02b000a102c05e8003021a12b2002c005017a000c01584c1225a0dc40868019003613b409c823302b2040414483a10dda00441188801002e033200dc003017a04342a084ac8033000c05e810d0056167c00bc02b0be612b2008c8d70c39001600283950005001602c8005002a00ac208801b00060b0400b804f009212b42a085f31822121443c837104a2112419b8011074243940dc4017800a00ac66484ac800b338c015400380560164001801b003a10440a980050086013c0248137011208a46718411005a00742c384d3095a119c2a085f318222f8c242887904a2125405f80f1198e187c00c8017004a100c0f287391ab6351c6ac86e1007100966fe8e0f1b5612c40cf40199c2a00dc0cf40058056000c2088cba8007130400280c7005600cc0028cc90452022400c84ad0bda1a7c0018a27009500660198e82800700ac0028025004e05640858002800b00ac2608005025e040c00c8b93084a0016019802b027201642608051000a01f2028c02b006604e409f811100b200cc05e807501c900ce028812d006501460158157021632ec02a83288067483401981fd016500ce0158157021613040888ed10d563054127835d01c500ae02886931d9a01442a0815f0a861a3402c84c1003e00ac1a6808d00c200cc0fd801b014229dc0438229032606546d380b700ed018601580250036005426080510d1a02ac12880590a82150c050808d003e057c1ca81b30066018404781fb06e20e8477f80bd005208c2015c05100b21a3426080d300a2150402c8543003e057c015819300660204043920d01b207f48fe40d9804e0a140a94087817a02240e181c1022e0032040c395073e06c2015c0510a8201642a1802b1e2e486c65d40338a860164019402b80a201642a1801f00560204019c105006607d2040c05900a2150c0af8541003e01840478081039605f404380590222137c12d402b80a2150c00f815f00560364019810481b301442a1815f0a820164015801f00c2023c040c2590102074406c8111067a11c206cc1c520ba06540f6839503d500ae02c81cb02fa00ac043c6bf06b2063c31f83ab220a06e2015c0590222096c08c8cbb24220f74015406180a2150402c8543003e057c030886502f9018604380d906960e541c982a521b2018206cc1eb035208346d6825d0412045c0e34087832a368c361800c80a3446400f8cab0222014402c80871da202f406c80e582de074206ccd6903963b4c0df40758d7e01d204fc1730395021e028912d07e2014402c801f002a03640dd407781fa063a028cbe100b201441f880150376007a028c09f1956008403b805117c248340ab9211026a0f741ba8ae680ef0394028ccab00a2021c05e809f00b2130403b811102fa1afc0c740e599562f840968157242204d41b983dd1171027e0578cab17c21a1c072805080ef00840b9809f020a061c1048ee519ba1524045844900ed05ce00f81d11e5a06a20b7ced303d9035e06b846a82db3cb400f41558d661ab430c8180826305f41c180f4825305f4352863f02f20052083c14d193103860f4892f00ae136a058c183023e062a04cc543020e0084098809903d202540a280b101c102660b38099025233cc00a41318a8602bc04c81a9031607242b4410782ce150c094815502ce026408381298a8a083c057819104161b0c1a18699070e0ee413582c70429041e352863d025102660b3809902da) (ReplayFast.packedGroup 6 0x1c00f818d039a09143614007800212b40cc81af031a04ac0e685f30d86093c7d88251002a073c39182ab002100060058001039a005c003800b000208fc35f818d0756006a00bc00b000e00040e6823f0d7e004600c818c8003001c0058017003a000402d8131002207aa000c017003a00540008575003e17cc2bb82510c86430a000c00701de005c00a80010972191425d84bd097e0d6400e806f000e047c090822106ae010c0b483830032022c16284490bd6179417a802e8003005c01583ab000100be11a805d0561008e0e480310089000600b8007023e045409080050046012c021807b03f208840ab815d06ea05240e484db017215bc2b481e1040a152c00080b5046a3782015c017000e012426e4027928a0942011c3ab000e07b41178022802f001c00b81ed045e00cc011c6bf0435005e0058007004e00ac0198017000e00d200bc015002e00bc2fe8022805f41dc0d040238d4618fc81e4017802a05fc0c18023040204244e3911f0d4e064c0378449002d00ae005802a804f002c013802b805e062c04a800701fe2d5c0f440278016005400380270bfa00ac0198189030607ac81e80b1206a432c0898345042600fc1fa80ad0c5a1ca413d4033801600be00d80188057002c0038027002a17f43bf911f225e1a9c31f84490a920e240c98150804f00540da817f004e068491981b920ee0102013c1b5003600ba003c02b0066007400381b5033606ac013802f9a0a06e2013c0270342061c361824f00760c3400a802f003e17d4761803905c500ee01381a1030e1afc08886c3049e06d404c83bf03fe076c0ea80910326005476280bb005e007c3ae9212805f04f48ce4007802a001c00f802b0bfa04f43144007805600ec05780330132011c1078191042a271c08481930bea00bc00390690349011e2fe8099008e447c351912f0d4e112431f8549044a0e22023c0af031e099c2fa85fd2426167c07583f10d4e44ec028403b858a006401d8033041600ac04c821b002a17f41558e790bce17a43ef864308921524112838c807700548bb802a806702bc015803303d6086c5538d05031d00ce005803303da04c401d824f1db63fca01dc12b003e00de0f4892f00a500ce064802b013200cc01d81cb119e00da01dc6bf02223bcc0ff81d50326079a019c09904322ef401b402b8016073400580cb013202bc547818c801700ac0198047006a02bc010804102fa061c0e8803503d2088c1dd83b901ba0814187813f125e007c09484e109ae153c01d82530015011e019802b009e01541c18059008e052c767805680b300cc02a804f00560d0c361805900ce077202cc383027e027c361813f003e095435f811500760d0c0e48f9f09b6468425e821d021202b41dd870913450156027802b00aa02bc0c581a9031e072426d86452342017a02ac04f003200ac02c818a809f00ac010802700aa01840278059a196060a027c0990042009c0d48059009d0186551803280b3093c823813f0392026c58a801e80ab008401380331546062a019c033043607b404a802b00aa007c361824f04b206fc5de904701362c5202ac1ed0056025402a8059204e04fc0c24059812a13547dd4055805602545de84da80a315240b040338042009c00c402b805607b40108051037e009c10d8033005601440df809500aa01641054051805607b41f88061015e086c02886c280c300ac0f682c5012a061483b8019043500ae1f8802b015e01840c581e9154607740c5816d0bda03142cf4061805600c402fc13f003d01661f883fd1b42007a02ac12b04210146127825918ee007a027d1af017a0d5c1a0863f00f20dd4771908904fa441484b81748057013c02883f100aa04ec01580310392007c63b824f18c6006408f80578306074c025405583a2002435f80190351014602780ff03d22d5c00c818a809f0084013805b0be2013c02880b1030601b41ae40519546016a027c021004e016c2f8826b035101361ca801a805b05342bd802d01b6237c0bd83ee80971b0c058835c809324bc1d58047039203ba023c009021d010e00e806f02d2053480281f0800b02f40028047015e010a023c047017a001408d90010a0a07e47b083950431011e05e8005008706b411540058182077400282370d7e0eac0c54005803a04ac00f801d015e062c35f86c30222093c002805f03b900f683b81f6803b0e84001801c806f2a342b74033845e1afa00ec043003a083c07d81e901c202640618057097205a406b401d8066005400e801f01be00f200ec0370706010c34e8033002a007402386c3049e012406783c50bea055c085859d168203b449f8316809302546bd80ff009207742fa826a80930b140a040478186072402b856f0ad21384813846b08e2136c0f180d50a920484224844b0aae12e43ac81a30b62064c36e8082803b0d0c105821706b2072400e80470092003c1288ec302820852024ce6b1f96097c10a4047803e037c022c13d162900ce0218021039a01140198145235e02f40b481068067011401081cd006e0d0c0198358808b010c01082070006030c0a24043804206dc01b804503a21b0c1278043008e007c2fa8fb1001e0942023c043004208e2021c1d1006e1b0c022801500863d0c001823a8087093c00f85f51f6209442fd8042808b005401b83a103a2080c10c81cb008a)) (q (ReplayFast.packedGroup 4 0x964008801e802f000400d837b002e008400f80070c4a008c09e80a50c510086038800080370e84000400b800e0004005801d0d6600140cc801f01ee3ba4730907b02aa0c342fc8fdd0c55002e000800b00d2006c0d481a1031600847858091039220a42b48167029a152404581610239008600580690036062c0d0800103520cac00f8021032200a405e837b043e21440e485690a9202742a68449028d00a600f800b00d2006c0c5802103220ff40d485051f2500860058001065617dc04b885c8037002c0648017800e1894256400b8016001c3128001015e004646b800d800e1894128823120820932005c00b000e007c09e87308017007c12c800703ba008c0e5400780020dc4003800b00220034127804a800f001c00081430031004600080a3000d003600080070286006400080070286092400585ad002207a40be824f125e00dc00f82d30bda1cb42bd813f001a336409983f11f3e00b2008c251000e00040a18021002a0924093824a8017001c0008029017a1b8c008800b003e00c40008007028624bc467825902e10046003800102860064305801f03d2077407f818b01a20052005c00700021b8c00f8031162a477c04d40078002001c005839b035d002e34e8007009a0062003c1cd031a051401e818d095a001c06481cc800f) (q (ReplayFast.packedGroup 3 0x60028041000a000400e80e90a8a0592002c001001a0024007818f000e062c00a832b010a007c00281a10016469c12782a505c203cc03f8f69032100160008007001e0024006818f002a021400f801d000a16ec2fb8026801f0e54000400d858a0064006800b8012062c005903503050036004818b0016060c006802503210036004800f01fa093c16285f31f620032007c00901fa093c0d48007058a000400e85f3019e3ec42b482510a92003c90f907a80130d0c008835900160022008c00b002208dc35f40118042001c00b81dd00360e0c31280110001008600b801b000e0e0c0058625000241dc0fa80118d86) (ReplayFast.packedGroup 1 0xc33f800080070ddc000c00300020014003862500120074098801903d5002600280070c4a00040be80190025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32193 : (runProg 6 (evenMask 217) (s32193,get4 s32193 0) p32193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h90 h91 h94 h95 h100 h104 h107 h108 h112 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32193 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4633 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R Z5395 u90 90),Z761,Z761⟩,⟨Z1735,(R Z6014 u108 108),Z1735,Z1735⟩,⟨Z2833,(R Z7445 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z267,(R (R Z4842 u100 100) u112 112),Z267,Z267⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5594 u100 100) u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u104 Z1962 104),Z6268,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z418 65),Z4989,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R Z5694 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z6538 u28 28),Z2253,Z2253⟩,Z3427⟩,⟨⟨Z584,Z5267,Z584,Z584⟩,⟨(R u84 Z1440 84),Z5827,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2547 121),(R Z6878 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z5411 u90 90),Z798,Z798⟩,⟨Z1768,Z6060,Z1768,Z1768⟩,⟨(R Z2875 u117 117),Z7505,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R Z298 u69 69),Z4867,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5632 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z6344 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨(R u84 Z1209 84),Z5714,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6628,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨Z629,Z5301,Z629,Z629⟩,⟨(R u95 (R u91 Z1586 91) 95),(R (R Z5843 u112 112) u117 117),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2613,Z6900,Z2613,Z2613⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z5527 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z6132 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z7651 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4894 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5651,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3319⟩,⟨⟨(R Z491 u90 90),Z5048,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1235,(R Z5761 u112 112),Z1235,Z1235⟩,⟨(R u126 Z2391 126),Z6708,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5342 u90 90),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1637 95),Z5861,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7049 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4797 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),(R Z5571 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6204,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7804 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4944 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R Z5669 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6480 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3375⟩,⟨⟨Z548,Z5233,Z548,Z548⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z5779 u117 117),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R u107 Z2444 107),Z6786,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3799⟩,⟨⟨(R u7 Z710 7),(R (R Z5362 u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5964,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2692 u20 20),(R Z7228 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4654 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z771,(R (R (R Z5399 u90 90) u112 112) u117 117),Z771,Z771⟩,⟨Z1746,(R Z6024 u116 116),Z1746,Z1746⟩,⟨Z2848,(R Z7452 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z272,(R Z4846 u100 100),Z272,Z272⟩,⟨(R u84 Z999 84),Z5606,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z6292,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4995 u100 100) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R Z5698 u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R Z6548 u28 28),Z2257,Z2257⟩,Z3445⟩,⟨⟨(R Z594 u108 108),(R Z5273 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5831,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2576,Z6886,Z2576,Z2576⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4734,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z807 u112 112),(R Z5415 u90 90),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1789 u43 43),Z6080,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7578 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),Z4882,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1025,(R Z5639 u117 117),Z1025,Z1025⟩,⟨(R u104 Z2059 104),Z6354,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u95 Z3247 95)⟩,⟨⟨Z466,Z5034,Z466,Z466⟩,⟨Z1217,(R Z5732 u112 112),Z1217,Z1217⟩,⟨Z2332,(R Z6646 u116 116),Z2332,Z2332⟩,Z3521⟩,⟨⟨Z641,Z5306,Z641,Z641⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R Z5848 u112 112) u117 117),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2623,(R Z6936 u28 28),Z2623,Z2623⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4780 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z5535 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6154 u108 108),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z7741 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4898 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5656 u100 100) u112 112),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6428,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3323⟩,⟨⟨(R Z515 u43 43),(R Z5052 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1254 57),Z5767,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,Z3651⟩,⟨⟨Z679,(R (R Z5348 u90 90) u117 117),Z679,Z679⟩,⟨(R u95 Z1641 95),(R Z5865 u117 117),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R Z2665 u123 123),(R Z7072 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4427⟩⟩,⟨⟨⟨Z163,(R Z4819 u112 112),Z163,Z163⟩,⟨(R u84 Z906 84),Z5579,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4948 u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R Z5681 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2185 u108 108),(R Z6494 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385⟩,⟨⟨Z555,Z5245,Z555,Z555⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5783 u117 117),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6814 u108 108),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R Z5371 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5976,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7293,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4666 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R Z5403 u90 90),Z778,Z778⟩,⟨Z1758,Z6036,Z1758,Z1758⟩,⟨Z2857,(R Z7470 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4852 u112 112),Z290,Z290⟩,⟨(R u84 Z1007 84),(R Z5613 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1996 7),Z6304,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z440,(R Z5000 u100 100),Z440,Z440⟩,⟨Z1191,(R (R Z5702 u100 100) u117 117),Z1191,Z1191⟩,⟨Z2261,(R (R Z6564 u28 28) u116 116),Z2261,Z2261⟩,Z3471⟩,⟨⟨(R Z598 u108 108),Z5287,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u95 Z1487 95),Z5835,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6890,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4743,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z5513,Z811,Z811⟩,⟨(R u107 Z1808 107),Z6100,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u104 Z2912 104),(R Z7591 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4886 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,(R Z5643 u117 117),Z1044,Z1044⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z6364 u28 28),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,(R u126 Z3292 126)⟩,⟨⟨Z477,(R Z5039 u112 112),Z477,Z477⟩,⟨Z1222,Z5741,Z1222,Z1222⟩,⟨Z2342,Z6664,Z2342,Z2342⟩,Z3547⟩,⟨⟨(R Z649 u69 69),Z5310,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u95 (R u91 Z1597 91) 95),(R Z5853 u117 117),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2631,(R Z6957 u116 116),Z2631,Z2631⟩,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4787 u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z869,Z5549,Z869,Z869⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4903,Z334,Z334⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5660 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6446,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R u91 Z522 91),(R (R Z5196 u90 90) u100 100),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1279 121),(R Z5771 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,Z6749,Z2411,Z2411⟩,Z3725⟩,⟨⟨Z693,(R (R Z5353 u90 90) u100 100),Z693,Z693⟩,⟨Z1659,(R Z5869 u117 117),Z1659,Z1659⟩,⟨Z2671,Z7112,Z2671,Z2671⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4824,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5583 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6232,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4969,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1139 7),(R Z5686 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),Z6508,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3412⟩,⟨⟨Z564,(R (R Z5251 u100 100) u112 112),Z564,Z564⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5787,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2507,(R (R Z6846 u28 28) u116 116),Z2507,Z2507⟩,Z3866⟩,⟨⟨(R u71 Z740 71),(R Z5376 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z7326,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,(R Z5407 u90 90),Z787,Z787⟩,⟨(R Z1762 u100 100),Z6052,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2868,(R (R Z7484 u108 108) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z294 u69 69),Z4862,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1017 84),Z5626,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6328,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3207 126)⟩,⟨⟨Z453,Z5011,Z453,Z453⟩,⟨Z1202,(R Z5706 u100 100),Z1202,Z1202⟩,⟨Z2295,(R Z6614 u108 108),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z620,(R Z5293 u112 112),Z620,Z620⟩,⟨(R u95 Z1582 95),(R (R Z5839 u112 112) u117 117),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2608 u116 116),Z6895,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z5522 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6124,Z1822,Z1822⟩,⟨(R Z2926 u116 116),(R Z7596 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4890 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R Z5647 u117 117),Z1054,Z1054⟩,⟨Z2083,(R Z6396 u116 116),Z2083,Z2083⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z487 u90 90),Z5044,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u84 Z1226 84),Z5746,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2347,(R (R Z6694 u108 108) u116 116),Z2347,Z2347⟩,Z3635⟩,⟨⟨Z653,(R Z5330 u90 90),Z653,Z653⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5857 u117 117),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2651,(R Z6982 u28 28),Z2651,Z2651⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4793 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z5567 u112 112),Z882,Z882⟩,⟨Z1902,Z6184,Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4932,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5665 u100 100) u112 112),Z1105,Z1105⟩,⟨Z2151,(R Z6456 u28 28),Z2151,Z2151⟩,Z3357⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5207 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5775 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2438 107),Z6779,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3752⟩,⟨⟨(R Z703 u94 94),(R (R Z5358 u90 90) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1677 1),Z5954,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2678,(R Z7159 u108 108),Z2678,Z2678⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5588 u100 100),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u104 Z1954 104),Z6248,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R u1 Z395 1),(R Z4979 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1158 71),(R (R Z5690 u100 100) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6524,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3420⟩,⟨⟨Z577,(R Z5256 u100 100),Z577,Z577⟩,⟨(R u91 Z1430 91),(R Z5821 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2530,(R Z6861 u116 116),Z2530,Z2530⟩,Z3999⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5380 u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1724,Z5998,Z1724,Z1724⟩,⟨Z2825,(R Z7413 u28 28),Z2825,Z2825⟩,(R Z4621 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4643,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,(R Z5396 u90 90),Z762,Z762⟩,⟨Z1737,(R Z6016 u108 108),Z1737,Z1737⟩,⟨Z2836,(R Z7446 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z268,(R Z4843 u100 100),Z268,Z268⟩,⟨(R u91 Z958 91),(R Z5595 u100 100),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1963 104),Z6272,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4991 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5695 u100 100),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2254,(R Z6542 u28 28),Z2254,Z2254⟩,Z3428⟩,⟨⟨Z586,(R Z5270 u112 112),Z586,Z586⟩,⟨Z1447,(R Z5828 u117 117),Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4709 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z801,(R (R Z5412 u90 90) u117 117),Z801,Z801⟩,⟨Z1771,(R Z6062 u28 28),Z1771,Z1771⟩,⟨(R Z2877 u117 117),(R Z7512 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4876 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5633 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6346,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z461,Z5020,Z461,Z461⟩,⟨Z1212,Z5715,Z1212,Z1212⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6632,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z631,(R Z5303 u117 117),Z631,Z631⟩,⟨(R u95 Z1588 95),(R Z5844 u112 112),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2618,Z6918,Z2618,Z2618⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z5529 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z7676 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4895,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5652,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6412 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3320⟩,⟨⟨(R Z492 u90 90),Z5049,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u57 Z1242 57),Z5762,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R Z6710 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5344 u90 90),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1638 95),Z5862,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7054,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4798 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z5575,Z897,Z897⟩,⟨(R (R Z1922 u69 69) u117 117),Z6208,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7813 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4945 u90 90) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R Z5670 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,Z3376⟩,⟨⟨Z550,(R Z5235 u100 100),Z550,Z550⟩,⟨(R u95 (R u91 Z1373 91) 95),Z5780,(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u107 Z2446 107),(R Z6789 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3800⟩,⟨⟨(R u7 Z714 7),(R Z5363 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5968,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R (R Z7253 u28 28) u108 108),Z2735,Z2735⟩,(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4655 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z772,(R (R Z5400 u90 90) u112 112),Z772,Z772⟩,⟨Z1755,Z6026,Z1755,Z1755⟩,⟨Z2850,Z7461,Z2850,Z2850⟩⟩,⟨⟨Z287,(R Z4847 u100 100),Z287,Z287⟩,⟨(R u84 Z1001 84),(R Z5610 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6296,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z430 65),(R Z4996 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5699 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2258,(R (R Z6554 u28 28) u108 108),Z2258,Z2258⟩,Z3446⟩,⟨⟨(R Z595 u108 108),Z5275,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5832 u117 117),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6887,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4082⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4735 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z808 u112 112),(R Z5416 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1790 u43 43),(R Z6086 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7587,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4883 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1032,Z5640,Z1032,Z1032⟩,⟨(R u104 Z2072 104),Z6356,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u95 Z3257 95)⟩,⟨⟨Z467,(R Z5036 u112 112),Z467,Z467⟩,⟨(R u84 Z1219 84),(R Z5736 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z6648 u116 116),Z2334,Z2334⟩,Z3524⟩,⟨⟨Z644,(R Z5307 u117 117),Z644,Z644⟩,⟨(R u95 (R u91 Z1592 91) 95),(R (R Z5849 u112 112) u117 117),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2625,Z6938,Z2625,Z2625⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z5540,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R Z6162 u116 116),Z1874,Z1874⟩,⟨(R u121 Z2951 121),(R Z7742 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4899 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5657 u100 100),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6440,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3324⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5053 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5768 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2403,Z6733,Z2403,Z2403⟩,Z3663⟩,⟨⟨Z680,(R Z5350 u90 90),Z680,Z680⟩,⟨(R u95 Z1642 95),Z5866,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2667,(R Z7078 u108 108),Z2667,Z2667⟩,Z4431⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4820,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z5580,Z909,Z909⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6226 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3043 u27 27) u43 43)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4950 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1129,(R Z5682 u100 100),Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R Z6496 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3386⟩,⟨⟨Z557,(R Z5247 u100 100),Z557,Z557⟩,⟨(R u91 Z1381 91),(R Z5784 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6840 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3825⟩,⟨⟨(R u71 Z733 71),(R Z5372 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7297 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4667 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,(R (R Z5404 u90 90) u117 117),Z779,Z779⟩,⟨(R Z1759 u100 100),Z6040,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2858,(R Z7472 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z291,Z4857,Z291,Z291⟩,⟨(R u84 Z1008 84),Z5615,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z6308,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3202 126)⟩,⟨⟨Z446,(R Z5001 u100 100),Z446,Z446⟩,⟨Z1196,(R (R Z5703 u100 100) u117 117),Z1196,Z1196⟩,⟨Z2262,(R Z6566 u28 28),Z2262,Z2262⟩,Z3472⟩,⟨⟨Z599,(R Z5288 u117 117),Z599,Z599⟩,⟨(R Z1498 u94 94),Z5836,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2596,(R Z6891 u28 28),Z2596,Z2596⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4744 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z5514 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z6104,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2914 104),(R (R Z7593 u28 28) u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4887 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,Z5644,Z1046,Z1046⟩,⟨(R (R u104 Z2080 104) u112 112),Z6380,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R u126 Z3294 126)⟩,⟨⟨Z479,(R Z5040 u112 112),Z479,Z479⟩,⟨Z1223,(R Z5743 u117 117),Z1223,Z1223⟩,⟨Z2344,(R Z6668 u116 116),Z2344,Z2344⟩,Z3613⟩,⟨⟨(R Z650 u69 69),Z5311,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5854,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4789 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z871,(R Z5562 u117 117),Z871,Z871⟩,⟨Z1895,Z6176,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4925 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5661 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u107 Z523 107),(R (R Z5201 u90 90) u112 112),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1280 121),(R Z5772 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2417,(R Z6754 u28 28),Z2417,Z2417⟩,Z3727⟩,⟨⟨(R Z699 u94 94),(R (R Z5355 u90 90) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5870 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,Z7122,Z2672,Z2672⟩,Z4459⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4826 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),Z5584,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1951 104),Z6236,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z387,Z4971,Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5687 u100 100) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),Z6512,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3413⟩,⟨⟨Z573,(R Z5252 u100 100),Z573,Z573⟩,⟨(R u91 Z1426 91),Z5788,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨(R u71 Z742 71),(R Z5377 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,Z5988,Z1714,Z1714⟩,⟨(R u126 Z2815 126),(R Z7341 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4695 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,(R (R Z5408 u90 90) u117 117),Z790,Z790⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨Z2869,(R Z7491 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z295 u69 69),Z4863,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5628 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6334 u108 108),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z456,Z5013,Z456,Z456⟩,⟨(R Z1203 u20 20),(R Z5707 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z6618,Z2310,Z2310⟩,Z3500⟩,⟨⟨Z621,(R (R Z5294 u112 112) u117 117),Z621,Z621⟩,⟨(R u95 Z1583 95),(R Z5840 u112 112),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2610 u116 116),(R Z6897 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z5524 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,Z6126,Z1826,Z1826⟩,⟨(R u57 Z2939 57),(R Z7633 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4891,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R Z5648 u117 117),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z6400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3315 u112 112)⟩,⟨⟨Z488,Z5045,Z488,Z488⟩,⟨(R u84 Z1227 84),(R Z5748 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2380 126),(R Z6700 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3637⟩,⟨⟨Z654,(R (R Z5333 u90 90) u112 112),Z654,Z654⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5858 u117 117),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2652,Z6985,Z2652,Z2652⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4794 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,(R (R Z5568 u112 112) u117 117),Z884,Z884⟩,⟨Z1908,Z6188,Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5666 u100 100),Z1108,Z1108⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6464,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5223 u100 100),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5776,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2439 107),Z6782,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3756⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1678 1),Z5956,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2680,(R Z7198 u108 108),Z2680,Z2680⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4836,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5591 u100 100) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z6252,Z1957,Z1957⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u1 Z396 1),Z4983,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),(R (R Z5691 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6526 u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3422⟩,⟨⟨Z578,(R Z5257 u100 100),Z578,Z578⟩,⟨(R u84 Z1437 84),(R Z5822 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),(R Z6865 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5381 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z6002,Z1726,Z1726⟩,⟨Z2826,(R Z7419 u108 108),Z2826,Z2826⟩,(R Z4622 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R (R Z5397 u90 90) u112 112),Z768,Z768⟩,⟨Z1743,Z6020,Z1743,Z1743⟩,⟨Z2839,(R Z7447 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z269,(R Z4844 u100 100),Z269,Z269⟩,⟨(R u84 Z997 84),(R Z5596 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z422 65),(R Z4992 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5696 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R Z6544 u28 28),Z2255,Z2255⟩,Z3441⟩,⟨⟨Z589,Z5271,Z589,Z589⟩,⟨Z1464,Z5829,Z1464,Z1464⟩,⟨(R Z2556 u117 117),Z6884,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4719 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z805,(R (R Z5413 u90 90) u117 117),Z805,Z805⟩,⟨(R Z1787 u43 43),(R Z6064 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2878,Z7515,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),(R Z4879 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5636 u112 112),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6348,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z462,(R Z5029 u112 112),Z462,Z462⟩,⟨(R u84 Z1213 84),Z5716,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6638 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨Z632,Z5304,Z632,Z632⟩,⟨(R u95 Z1589 95),(R Z5845 u112 112),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2619,(R Z6922 u28 28),Z2619,Z2619⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4777 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z5530 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7696 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4896,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R Z5653 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6422,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨Z493,Z5050,Z493,Z493⟩,⟨(R u57 Z1244 57),Z5763,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3647⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5345 u90 90) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1639 95),(R Z5863 u117 117),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7058 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4419⟩⟩,⟨⟨⟨Z141,(R Z4814 u100 100),Z141,Z141⟩,⟨(R u84 Z902 84),(R Z5577 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6212,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),(R Z7827 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4946 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1126 u94 94),(R Z5671 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,(R Z6488 u116 116),Z2180,Z2180⟩,Z3382⟩,⟨⟨Z551,Z5237,Z551,Z551⟩,⟨(R u91 Z1375 91),Z5781,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2451 u112 112),(R Z6791 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3821⟩,⟨⟨(R u7 Z716 7),(R Z5365 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5972,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7256 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4659 u112 112) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,(R (R Z5401 u90 90) u112 112),Z774,Z774⟩,⟨Z1756,Z6028,Z1756,Z1756⟩,⟨Z2851,(R Z7466 u116 116),Z2851,Z2851⟩⟩,⟨⟨Z288,(R Z4848 u100 100),Z288,Z288⟩,⟨(R u84 Z1002 84),Z5611,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6298,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z431 65),(R Z4997 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5700 u100 100),Z1182,Z1182⟩,⟨Z2259,(R Z6560 u28 28),Z2259,Z2259⟩,Z3469⟩,⟨⟨(R Z596 u108 108),Z5276,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5833 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6888,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4091⟩⟩,⟨⟨⟨Z35,Z4737,Z35,Z35⟩,⟨(R Z809 u112 112),(R Z5417 u90 90),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1791 u43 43),Z6092,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7589 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4884 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1038,Z5641,Z1038,Z1038⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6358,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,(R Z3258 u123 123)⟩,⟨⟨Z470,(R Z5037 u112 112),Z470,Z470⟩,⟨(R u84 Z1220 84),(R Z5737 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,Z6650,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R Z646 u69 69),(R Z5308 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u95 Z1594 95),(R Z5850 u112 112),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2626,(R Z6949 u28 28),Z2626,Z2626⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,(R Z5544 u112 112),Z859,Z859⟩,⟨Z1879,(R Z6164 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4901,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5658 u100 100),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6442 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3326⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5054,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5769 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2404,(R Z6738 u28 28),Z2404,Z2404⟩,Z3666⟩,⟨⟨Z683,(R Z5351 u90 90),Z683,Z683⟩,⟨Z1652,Z5867,Z1652,Z1652⟩,⟨Z2668,Z7089,Z2668,Z2668⟩,Z4439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4821,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z915 u90 90),(R Z5581 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6228 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3071⟩,⟨⟨(R u71 Z368 71),(R Z4951 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5684 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6502,Z2187,Z2187⟩,Z3388⟩,⟨⟨Z559,(R Z5248 u100 100),Z559,Z559⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5785 u117 117),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6841 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3850⟩,⟨⟨(R u71 Z736 71),(R Z5374 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5980,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z7314,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4671 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z5405 u90 90),Z780,Z780⟩,⟨(R Z1760 u100 100),Z6044,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2859,Z7473,Z2859,Z2859⟩⟩,⟨⟨Z292,Z4860,Z292,Z292⟩,⟨(R u84 Z1010 84),Z5616,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6312 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z450,Z5002,Z450,Z450⟩,⟨Z1197,(R (R Z5704 u100 100) u117 117),Z1197,Z1197⟩,⟨(R Z2264 u43 43),(R Z6568 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3489⟩,⟨⟨Z609,Z5290,Z609,Z609⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5837,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2605,Z6893,Z2605,Z2605⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z5519,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u104 Z2920 104),(R Z7594 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4888 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,Z5645,Z1047,Z1047⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6386 u108 108),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u126 Z3301 126)⟩,⟨⟨Z481,(R Z5041 u112 112),Z481,Z481⟩,⟨Z1224,Z5744,Z1224,Z1224⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,Z3632⟩,⟨⟨(R Z651 u69 69),Z5312,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u95 Z1603 95),Z5855,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R Z2636 u179 179),(R Z6972 u28 28),(R Z2636 u179 179),(R Z2636 u179 179)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4791 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z5564,Z873,Z873⟩,⟨Z1897,Z6180,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4929,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5662 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2140,Z6450,Z2140,Z2140⟩,Z3353⟩,⟨⟨(R u107 Z526 107),(R (R Z5204 u90 90) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1296,(R Z5773 u112 112),Z1296,Z1296⟩,⟨(R Z2423 u43 43),(R Z6760 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3729⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5871 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,(R (R Z7133 u28 28) u108 108),Z2674,Z2674⟩,Z4463⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4830,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z941 u20 20) u27 27),Z5586,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1952 104),Z6240,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z389 1),(R Z4972 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5688 u100 100) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),(R Z6518 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3415⟩,⟨⟨Z574,(R Z5253 u100 100),Z574,Z574⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5817 u112 112),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u57 Z2512 57),Z6856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3975⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5378 u90 90) u117 117),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1717,(R Z5990 u28 28),Z1717,Z1717⟩,⟨(R u126 Z2816 126),(R Z7354 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4699,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,(R Z5409 u90 90),Z795,Z795⟩,⟨(R Z1764 u100 100),Z6056,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2873 u117 117),(R Z7502 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4864 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5629,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2016 71),Z6340,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211⟩,⟨⟨Z458,Z5015,Z458,Z458⟩,⟨(R Z1205 u20 20),(R Z5710 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,Z6620,Z2313,Z2313⟩,Z3501⟩,⟨⟨Z626,(R Z5296 u112 112),Z626,Z626⟩,⟨(R u95 (R u91 Z1584 91) 95),(R Z5841 u112 112),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨Z2611,Z6898,Z2611,Z2611⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4768 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R (R Z5525 u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6128,Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z7636,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4892,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5649 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2091 57),Z6404,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3317⟩,⟨⟨(R Z489 u90 90),Z5046,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1228,Z5750,Z1228,Z1228⟩,⟨(R u126 Z2382 126),(R Z6702 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3641⟩,⟨⟨Z657,(R Z5338 u90 90),Z657,Z657⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5859 u117 117),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2655,Z7038,Z2655,Z2655⟩,Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4795 u90 90) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),(R Z5569 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u69 69),Z6192,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7799 u108 108),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4940 u90 90) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R Z5667 u100 100),Z1112,Z1112⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6468,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨Z546,(R Z5228 u112 112),Z546,Z546⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5777,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2440 107),(R Z6783 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3757⟩,⟨⟨Z705,(R (R Z5360 u90 90) u100 100),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,(R Z7200 u116 116),Z2683,Z2683⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5592 u100 100),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1960,(R Z6256 u28 28),Z1960,Z1960⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u1 Z398 1),(R Z4984 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5692 u100 100) u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6528 u116 116),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3424⟩,⟨⟨Z580,(R Z5261 u112 112),Z580,Z580⟩,⟨(R u84 Z1438 84),Z5823,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),(R Z6867 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5390 u90 90) u112 112),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1729,Z6004,Z1729,Z1729⟩,⟨Z2827,Z7436,Z2827,Z2827⟩,(R Z4623 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4650 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,(R (R Z5398 u90 90) u112 112),Z770,Z770⟩,⟨Z1744,(R Z6022 u116 116),Z1744,Z1744⟩,⟨Z2840,(R (R Z7451 u28 28) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z270,(R (R Z4845 u100 100) u117 117),Z270,Z270⟩,⟨(R u84 Z998 84),(R Z5597 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1977,(R Z6288 u116 116),Z1977,Z1977⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4994 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5697 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2256,(R Z6546 u28 28),Z2256,Z2256⟩,Z3443⟩,⟨⟨Z593,Z5272,Z593,Z593⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5830,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2560,Z6885,Z2560,Z2560⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4731,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z806 u112 112),(R (R Z5414 u90 90) u117 117),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1788,Z6076,Z1788,Z1788⟩,⟨Z2885,(R Z7568 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z305 7),Z4881,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1024,Z5638,Z1024,Z1024⟩,⟨(R u71 Z2023 71),Z6352,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z464,Z5033,Z464,Z464⟩,⟨(R u84 Z1215 84),Z5730,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2325,Z6644,Z2325,Z2325⟩,Z3519⟩,⟨⟨Z635,Z5305,Z635,Z635⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5846 u112 112),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2620,Z6932,Z2620,Z2620⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4779,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R Z5531 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6148,Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7732 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z329 71),Z4897,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R Z5655 u100 100),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6424,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322⟩,⟨⟨(R Z514 u27 27),(R Z5051 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1245 57),Z5766,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2396 u112 112),Z6716,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3649⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5346 u90 90),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1640 95),(R Z5864 u117 117),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7068,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4816,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),Z5578,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,(R Z6218 u108 108),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R (R Z7828 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4947 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u94 94),(R (R Z5680 u100 100) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u108 108),Z6492,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3384⟩,⟨⟨Z553,Z5239,Z553,Z553⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5782,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5366 u90 90) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z5974,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7288 u108 108) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4663 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,(R (R Z5402 u90 90) u112 112),Z777,Z777⟩,⟨Z1757,Z6032,Z1757,Z1757⟩,⟨Z2856,Z7467,Z2856,Z2856⟩⟩,⟨⟨Z289,Z4849,Z289,Z289⟩,⟨(R u84 Z1004 84),Z5612,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),Z6300,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z436,(R Z4999 u100 100),Z436,Z436⟩,⟨Z1184,(R Z5701 u100 100),Z1184,Z1184⟩,⟨Z2260,(R (R Z6562 u28 28) u116 116),Z2260,Z2260⟩,Z3470⟩,⟨⟨(R Z597 u108 108),(R Z5285 u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u95 Z1484 95),(R Z5834 u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6889,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4739 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z810 u112 112),(R Z5509 u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u107 Z1805 107),(R Z6096 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7590 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4885 u112 112) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1041,Z5642,Z1041,Z1041⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6360,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,(R u126 Z3291 126)⟩,⟨⟨Z473,(R (R Z5038 u112 112) u117 117),Z473,Z473⟩,⟨(R u84 Z1221 84),Z5738,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,Z6652,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R Z647 u69 69),(R Z5309 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u95 Z1595 95),(R Z5852 u112 112),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2630,Z6952,Z2630,Z2630⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4785 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z5546,Z864,Z864⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z7745 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4902,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5659 u100 100) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z6444 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3327⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5056,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5770 u112 112) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2409,(R Z6744 u108 108),Z2409,Z2409⟩,Z3670⟩,⟨⟨Z689,(R (R Z5352 u90 90) u100 100),Z689,Z689⟩,⟨(R Z1658 u94 94),Z5868,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2669,(R Z7097 u28 28),Z2669,Z2669⟩,Z4451⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4822 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z917,(R Z5582 u117 117),Z917,Z917⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6230,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3079⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4967 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1135 7),(R Z5685 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u108 108),Z6504,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨Z561,(R Z5250 u100 100),Z561,Z561⟩,⟨(R (R u91 Z1391 91) u123 123),Z5786,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6844 u28 28) u108 108),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3854⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5375 u90 90) u112 112),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1706,Z5984,Z1706,Z1706⟩,⟨(R u126 Z2812 126),(R Z7322 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,(R Z5406 u90 90),Z785,Z785⟩,⟨(R Z1761 u100 100),Z6046,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2860,(R Z7477 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z293,(R Z4861 u112 112),Z293,Z293⟩,⟨(R u84 Z1013 84),(R Z5625 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6324,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3205 126)⟩,⟨⟨Z452,Z5010,Z452,Z452⟩,⟨Z1198,(R Z5705 u100 100),Z1198,Z1198⟩,⟨(R Z2266 u43 43),Z6602,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3491⟩,⟨⟨Z615,Z5291,Z615,Z615⟩,⟨(R u95 Z1581 95),(R Z5838 u112 112),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2607 u116 116),Z6894,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4113⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),(R Z5521 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R u104 Z2924 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z316 7),Z4889,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1051,Z5646,Z1051,Z1051⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z6392,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,(R u126 Z3303 126)⟩,⟨⟨Z484,Z5042,Z484,Z484⟩,⟨(R u84 Z1225 84),Z5745,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2346,(R Z6690 u108 108),Z2346,Z2346⟩,Z3633⟩,⟨⟨Z652,(R (R Z5328 u90 90) u100 100),Z652,Z652⟩,⟨Z1606,Z5856,Z1606,Z1606⟩,⟨(R Z2638 u179 179),Z6975,(R Z2638 u179 179),(R Z2638 u179 179)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4792 u90 90) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,(R Z5566 u112 112),Z881,Z881⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R Z7753 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4930 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z5664 u100 100),Z1103,Z1103⟩,⟨Z2145,Z6452,Z2145,Z2145⟩,Z3355⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5206 u90 90),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5774,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2427 u43 43),(R Z6762 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3750⟩,⟨⟨(R Z702 u94 94),(R (R Z5357 u90 90) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),Z5872,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,(R Z7154 u108 108),Z2677,Z2677⟩,Z4467⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4831 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5587 u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1953 104),Z6244,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z392 1),Z4977,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6520 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3417⟩,⟨⟨Z575,(R (R Z5254 u100 100) u117 117),Z575,Z575⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z5819 u112 112) u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u57 Z2518 57),(R Z6859 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3982⟩,⟨⟨(R u71 Z746 71),(R Z5379 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R Z5992 u28 28),Z1723,Z1723⟩,⟨(R u126 Z2818 126),(R Z7401 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,(R Z5410 u90 90),Z796,Z796⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R Z2874 u117 117),Z7504,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4866,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5630,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6342 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3228⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨(R Z1207 u20 20),Z5712,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6622 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨Z628,(R Z5297 u112 112),Z628,Z628⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5842 u112 112),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R Z2612 u116 116),(R Z6899 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4772 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z5526 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z6130 u28 28),Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4893,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5650,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u57 Z2093 57),Z6408,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3318⟩,⟨⟨(R Z490 u90 90),(R Z5047 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1232,Z5752,Z1232,Z1232⟩,⟨(R u126 Z2384 126),(R Z6704 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩,⟨⟨Z663,(R (R Z5340 u90 90) u100 100),Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5860,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,(R Z7043 u28 28),Z2658,Z2658⟩,Z4403⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4796 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),(R Z5570 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6196 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4941 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R Z5668 u100 100) u117 117),Z1114,Z1114⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6472,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3373⟩,⟨⟨Z547,Z5230,Z547,Z547⟩,⟨(R u91 Z1370 91),Z5778,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2441,Z6785,Z2441,Z2441⟩,Z3765⟩,⟨⟨(R u7 Z707 7),(R (R Z5361 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u20 20),(R Z7217 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4841 u100 100),Z247,Z247⟩,⟨(R u84 Z950 84),(R Z5593 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1961 104),Z6264,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u65 Z415 65),Z4985,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5693 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6532,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3425⟩,⟨⟨Z583,Z5266,Z583,Z583⟩,⟨Z1439,Z5826,Z1439,Z1439⟩,⟨(R u121 Z2542 121),(R Z6870 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4031⟩,⟨⟨Z758,(R Z5392 u90 90),Z758,Z758⟩,⟨Z1734,Z6008,Z1734,Z1734⟩,⟨Z2830,(R Z7442 u116 116),Z2830,Z2830⟩,Z4631⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32193 ok32193)
