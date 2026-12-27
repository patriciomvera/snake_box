import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918834387058524214) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 101166076330020) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 3211615)) (node (node (lf 221195) (lf 119853479051336) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 891817185730150462) (lf 3288719399) (lf 3288719399)) (lf 12691792317210304249880) (lf 116555749425159)) (node (node (lf 5570224147) (lf 7305604282303086018568) (lf 5570224147) (lf 5570224147)) (lf 12416639157) (lf 62129856897071) (lf 981868288362102808)) (node (node (lf 828746454143238280) (lf 101165002129428) (lf 828746454143238280) (lf 828746454143238280)) (lf 97926090784102505085681668) (lf 3260687) (lf 981879283478380588))) (node (node (node (lf 1204359) (lf 100062404050998) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7305793449980110340134) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 954846692946640920)) (node (node (lf 112711552966797) (lf 981896875664425036) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 999913472794493008) (lf 16040583343) (lf 16040583343)) (lf 6510338127) (lf 8264843990133075312664)) (node (node (lf 83418980840614172431630340) (lf 792708307113869320) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12752142506) (lf 974947) (lf 8043645193033766928412)) (node (node (lf 18143888187405) (lf 7674737329858134196246) (lf 18143888187405) (lf 18143888187405)) (lf 44535120453701) (lf 3178785) (lf 864790089333997620))) (node (node (node (lf 2483134469) (lf 918839884616663104) (lf 2483134469) (lf 2483134469)) (node (lf 1515657) (lf 101166881636400) (lf 1515657) (lf 1515657)) (lf 6107603027) (lf 94562832187399)) (node (node (lf 1302667) (lf 116555346903124) (lf 1302667) (lf 1302667)) (lf 3557187619) (lf 53332622835744) (lf 8043600154838469885976)) (node (node (lf 6641530511650192507012) (lf 828743704692031500) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362584112) (lf 2105581) (lf 7822230229749414133804)) (node (node (lf 4228112411) (lf 7453376403172240179226) (lf 4228112411) (lf 4228112411)) (lf 99740291179273090748661770) (lf 3260715) (lf 918833287144243252))) (node (node (node (lf 319495) (lf 105559962189888) (lf 319495) (lf 319495)) (node (lf 26391299309604) (lf 107764488273988) (lf 26391299309604) (lf 26391299309604)) (lf 117112149942421) (lf 954868679756480523)) (node (node (lf 3288473609) (lf 123152819322976) (lf 3288473609) (lf 3288473609)) (lf 101167217918116) (lf 55531914428452) (lf 83569595187224)) (node (node (lf 1253401) (lf 7305703363693911605260) (lf 1253401) (lf 1253401)) (lf 14161584323) (lf 3350935) (lf 918828887084433452)) (node (node (lf 53330676293657) (lf 130854232637472) (lf 53330676293657) (lf 53330676293657)) (lf 112713566560397) (lf 3260743) (lf 98963563511860)))) (node (node (node (node (lf 548869) (lf 954863183406465078) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 828755801064947750) (lf 55528894275619) (lf 55528894275619)) (lf 7449862223) (lf 3285391)) (node (node (lf 1269899) (lf 123152416637000) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1071961172301512766) (lf 4228243499) (lf 4228243499)) (lf 51683154083914) (lf 119854284357643)) (node (node (lf 10403111059) (lf 882780298318970888) (lf 10403111059) (lf 10403111059)) (lf 12416639129) (lf 7449927727) (lf 1008889886931681304)) (node (node (lf 10404098780955983101962) (lf 101165002588180) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 116561924366530) (lf 3195157) (lf 1008900881242652716))) (node (node (node (lf 1335435) (lf 100063075188790) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 891803991590617126) (lf 11745419427) (lf 11745419427)) (lf 101553310987325458780586000) (lf 774704900767711243)) (node (node (lf 139275) (lf 112157031956556) (lf 139275) (lf 139275)) (lf 35737416605713) (lf 15101321423) (lf 774702705502683160)) (node (node (lf 117108525670547) (lf 101164197281800) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 811059) (lf 85768618442780)) (node (node (lf 17594132365324) (lf 999881586957287446) (lf 17594132365324) (lf 17594132365324)) (lf 44535120453641) (lf 3326241) (lf 864790091213045812))) (node (node (node (lf 9463472261) (lf 954868680964603968) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 7674737344151785357360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295916691) (lf 94565516541963)) (node (node (lf 1433735) (lf 116555749605460) (lf 1433735) (lf 1433735)) (lf 12148170915) (lf 15101313232) (lf 819738702581776408)) (node (node (lf 7822230220957683957892) (lf 7305604284502109274124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115624272048) (lf 7919747134) (lf 7822239236948668891180)) (node (node (lf 10671579287) (lf 936833390794637338) (lf 10671579287) (lf 10671579287)) (lf 981897982156300426) (lf 3211569) (lf 954862083894837300))) (node (node (node (lf 1368199) (lf 105560633327680) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1071965575314260038) (lf 97318390292621) (lf 97318390292621)) (lf 14295793812) (lf 105560632983563)) (node (node (lf 5436219409) (lf 7517028452) (lf 5436219409) (lf 5436219409)) (lf 1499191) (lf 531485236082262054) (lf 7822338305145354944536)) (node (node (lf 18143619768329) (lf 101164465717260) (lf 18143619768329) (lf 18143619768329)) (lf 15235342531) (lf 3260681) (lf 94564711465004)) (node (node (lf 87046201075363972919787536) (lf 999903577189629984) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 130305886822541) (lf 3342667) (lf 7822284278442500816950)))) (node (node (node (node (lf 286739) (lf 981884781036519478) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 882806693175001126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040730831) (lf 83571943604235)) (node (node (lf 80999653353768227677749252) (lf 7517012040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8191246189211708604484) (lf 7449600047) (lf 7449600047)) (lf 122610245066907) (lf 7114358795)) (node (node (lf 1220629) (lf 7231862342004387381256) (lf 1220629) (lf 1220629)) (lf 12416622745) (lf 16040706222) (lf 83570400772120)) (node (node (lf 10537361555) (lf 7305658333195195957270) (lf 10537361555) (lf 10537361555)) (lf 954875284410613892) (lf 3211543) (lf 94565114363948))) (node (node (node (lf 1597603) (lf 1008911876090298432) (lf 1597603) (lf 1597603)) (node (lf 1515687) (lf 891813892698193962) (lf 1515687) (lf 1515687)) (lf 123709085556881) (lf 981870486713761803)) (node (node (lf 385055) (lf 981901273845153876) (lf 385055) (lf 385055)) (lf 11216124826914795126800) (lf 1008928926708908190) (lf 7084360455804573614104)) (node (node (lf 117108525703317) (lf 7674728314962298044424) (lf 117108525703317) (lf 117108525703317)) (lf 12953575607) (lf 1859763) (lf 954848890426392604)) (node (node (lf 10537353356) (lf 7305658335394219212826) (lf 10537353356) (lf 10537353356)) (lf 48933166948361) (lf 3211559) (lf 918833285130944564))) (node (node (node (lf 11074117765) (lf 981890278594658368) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 882809992917844030) (lf 11745468587) (lf 11745468587)) (lf 14698569923) (lf 98963563118603)) (node (node (lf 1695919) (lf 1008926170815397978) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 6913040483) (lf 864774698050256920)) (node (node (lf 10256524826167014998022) (lf 891789696731185164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 140750441873584) (lf 2105537) (lf 819749697698054188)) (node (node (lf 14966579351) (lf 936839987327189024) (lf 14966579351) (lf 14966579351)) (lf 44535388921925) (lf 3350935) (lf 981883681659109428))) (node (node (node (lf 79791760533807327459983364) (lf 112157031759944) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 999913478834339920) (lf 130303739076749) (lf 130303739076749)) (lf 14899888326) (lf 9060515912)) (node (node (lf 11879456905) (lf 7305541231908302716936) (lf 11879456905) (lf 11879456905)) (lf 101717107957911) (lf 60480320782378) (lf 918817893981454360)) (node (node (lf 48930482233365) (lf 7453376395475658784780) (lf 48930482233365) (lf 48930482233365)) (lf 1613893) (lf 3195149) (lf 8043699245025388494892)) (node (node (lf 2886000675) (lf 909835981346619424) (lf 2886000675) (lf 2886000675)) (lf 1062962225558880396) (lf 3260753) (lf 918834384642572342)))) (node (node (node (node (lf 1106053) (lf 1008906378800791606) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 101166210547750) (lf 12148121765) (lf 12148121765)) (lf 14966972615) (lf 702645113813434392)) (node (node (lf 95118293082253) (lf 8043735291414593568844) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 999906875724726340) (lf 11745452199) (lf 11745452199)) (lf 122060489179290) (lf 7517028363)) (node (node (lf 46732801155093) (lf 7305658325498614562824) (lf 46732801155093) (lf 46732801155093)) (lf 12819259563) (lf 7584202800) (lf 8043591149838238384156)) (node (node (lf 1286173) (lf 101165136805910) (lf 1286173) (lf 1286173)) (lf 12027628456416746422278) (lf 3326231) (lf 8043600170231632674868))) (node (node (node (lf 1409359877) (lf 7822338327135587500096) (lf 1409359877) (lf 1409359877)) (node (lf 1515685) (lf 7674737340853250474026) (lf 1515685) (lf 1515685)) (lf 1008921229322190992) (lf 810742499986800684)) (node (node (lf 1187975) (lf 1008922871609426004) (lf 1187975) (lf 1187975)) (lf 11879686289) (lf 53332689952801) (lf 810731502655930392)) (node (node (lf 99516339626117) (lf 7674737322161552801800) (lf 99516339626117) (lf 99516339626117)) (lf 12819292319) (lf 974903) (lf 1008892085283848220)) (node (node (lf 2214846487) (lf 936849887898239002) (lf 2214846487) (lf 2214846487)) (lf 58829979623499) (lf 3326247) (lf 98963160629300))) (node (node (node (lf 13221798021) (lf 1008911876358930496) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 999903583229689918) (lf 26941055131685) (lf 26941055131685)) (lf 48384216547396) (lf 105557948628999)) (node (node (lf 2214731789) (lf 119854284456026) (lf 2214731789) (lf 2214731789)) (lf 3557179428) (lf 7181492323) (lf 918817891968155672)) (node (node (lf 12282175639) (lf 828755799320117260) (lf 12282175639) (lf 12282175639)) (lf 5570601027) (lf 3227907) (lf 8043645201829859950636)) (node (node (lf 35736342732825) (lf 107764488110112) (lf 35736342732825) (lf 35736342732825)) (lf 43985633099788) (lf 3342661) (lf 1008905279423381556))) (node (node (node (lf 10268778629) (lf 1008922871206674504) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 7305793463174249873470) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287332425) (lf 112157300195339)) (node (node (lf 1543675923) (lf 7231799291609604079624) (lf 1543675923) (lf 1543675923)) (lf 855785096552530070) (lf 1957999) (lf 954846690597830680)) (node (node (lf 101715094462613) (lf 8781559983183671934988) (lf 101715094462613) (lf 101715094462613)) (lf 55530505183301) (lf 3326221) (lf 8265096202707324796972)) (node (node (lf 11476983971) (lf 828753601907441700) (lf 11476983971) (lf 11476983971)) (lf 5436465223) (lf 3227993) (lf 100062672257078))))) (node (node (node (node (node (lf 90117) (lf 8043735279319965663286) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 882795692824231972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449731147) (lf 3244383)) (node (node (lf 352267) (lf 119854284357704) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 936853182003937342) (lf 4228259887) (lf 4228259887)) (lf 1549291054346862616) (lf 1008926169741606919)) (node (node (lf 10134659219) (lf 7674539163777948139528) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 7584210991) (lf 981868288764755992)) (node (node (lf 101165338640520) (lf 891794094777696276) (lf 101165338640520) (lf 101165338640520)) (lf 97926681115943860034904068) (lf 3293455) (lf 981879283612598316))) (node (node (node (lf 1335431) (lf 100062672486454) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 882796792335859750) (lf 30239724199971) (lf 30239724199971)) (lf 62127843418185) (lf 981868290710913048)) (node (node (lf 6346382602072256233604) (lf 981896876067078220) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1450033) (lf 12913153249393756454942) (lf 702645112269930520)) (node (node (lf 99516071190675) (lf 882806691161735176) (lf 99516071190675) (lf 99516071190675)) (lf 12752142490) (lf 974931) (lf 864776897878818844)) (node (node (lf 144131132739452940) (lf 891795195497594902) (lf 144131132739452940) (lf 144131132739452940)) (lf 48933166964805) (lf 3211553) (lf 7822284277342989189172))) (node (node (node (lf 4630618117) (lf 8043735284817523802176) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 7305766433879904206896) (lf 828759099600830600) (lf 828759099600830600)) (lf 1745107) (lf 954857684640038919)) (node (node (lf 1433739) (lf 116555749556308) (lf 1433739) (lf 1433739)) (lf 3557187603) (lf 53332220182560) (lf 819738701776470040)) (node (node (lf 7822122132367603810436) (lf 6272568601973985820684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362584096) (lf 2097388) (lf 8264952087519248678956)) (node (node (lf 6375596059) (lf 7674737332057157451802) (lf 6375596059) (lf 6375596059)) (lf 120410282221763) (lf 3309867) (lf 918833287546896436))) (node (node (node (lf 581639) (lf 105560230625344) (lf 581639) (lf 581639)) (node (lf 26391299309580) (lf 1071964475802632260) (lf 26391299309580) (lf 26391299309580)) (lf 14295908548) (lf 981890277923356683)) (node (node (lf 5435957257) (lf 123152819339360) (lf 5435957257) (lf 5435957257)) (lf 101167217918100) (lf 6778552356) (lf 83569729404952)) (node (node (lf 18143619768341) (lf 891813890684928012) (lf 18143619768341) (lf 18143619768341)) (lf 15235326147) (lf 3178761) (lf 954857684640268332)) (node (node (lf 87045020344130017658339344) (lf 891817184522125344) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 130306155323589) (lf 3342663) (lf 98963160875060)))) (node (node (node (node (lf 155655) (lf 954863183674900534) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 828759099599880230) (lf 55528894341157) (lf 55528894341157)) (lf 14027448523) (lf 3252619)) (node (node (lf 1400971) (lf 123152819290184) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 7453376426261984362564) (lf 7449468971) (lf 7449468971)) (lf 51683154083866) (lf 123152416636939)) (node (node (lf 12013723795) (lf 891787497707929608) (lf 12013723795) (lf 12013723795)) (lf 12953526453) (lf 1958094) (lf 83569729634328)) (node (node (lf 85232590831888008332066826) (lf 7305604289999667413014) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 954875284410613892) (lf 3227925) (lf 1008900881376870444))) (node (node (node (lf 1597579) (lf 918839882200711232) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 936839987864404006) (lf 12282290339) (lf 12282290339)) (lf 101553901283135817486237712) (lf 864776894657298443)) (node (node (lf 385041) (lf 112157300392012) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 15101321375) (lf 774702705905336344)) (node (node (lf 117110136283283) (lf 1071957875511640072) (lf 117110136283283) (lf 117110136283283)) (lf 4362592311) (lf 679987) (lf 85769021095964)) (node (node (lf 86322065875085) (lf 101165404782618) (lf 86322065875085) (lf 86322065875085)) (lf 48933166964745) (lf 3178789) (lf 864790091347263540))) (node (node (node (lf 10000343173) (lf 954868681233039424) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 891809489148756016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1794259) (lf 864790088797028363)) (node (node (lf 1695879) (lf 1008926170010091610) (lf 1695879) (lf 1695879)) (lf 12148170899) (lf 17181712606) (lf 864774696171208728)) (node (node (lf 7822230220957885309060) (lf 7453178237092054122508) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1153027620231119024) (lf 7919616062) (lf 8043600165833586163756)) (node (node (lf 12819095707) (lf 891802890870751264) (lf 12819095707) (lf 12819095707)) (lf 981896882577490058) (lf 3244337) (lf 954862084163272756))) (node (node (node (lf 1630343) (lf 954875276826345544) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 936859785516154954) (lf 95119232770189) (lf 95119232770189)) (lf 14967005383) (lf 116557292929096)) (node (node (lf 9731940489) (lf 7517061220) (lf 9731940489) (lf 9731940489)) (lf 34638307581975) (lf 61030076604459) (lf 8043699234030272217112)) (node (node (lf 48930482233367) (lf 7453340366678639755276) (lf 48930482233367) (lf 48930482233367)) (lf 14161633475) (lf 3293449) (lf 94564845682732)) (node (node (lf 1335331) (lf 891820483057057824) (lf 1335331) (lf 1335331)) (lf 1062963875027697860) (lf 3178833) (lf 8043645207327418089526)))) (node (node (node (node (lf 548883) (lf 981884781170737206) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 891813892429758502) (lf 11611185315) (lf 11611185315)) (lf 13893198023) (lf 85771235328007)) (node (node (lf 81000833945388945089052676) (lf 7114375240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8781541999571487998020) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 7517011975)) (node (node (lf 29139004465171) (lf 738665111585325064) (lf 29139004465171) (lf 29139004465171)) (lf 1581241) (lf 16040706222) (lf 6715425576528734748700)) (node (node (lf 14698127515) (lf 7305703369191469744150) (lf 14698127515) (lf 14698127515)) (lf 116561924366468) (lf 3227927) (lf 94565517049900))) (node (node (node (lf 7158066364012550996100) (lf 105559827742784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368201) (lf 7305793452179133595690) (lf 1368201) (lf 1368201)) (lf 123159329751244) (lf 1008892084880637963)) (node (node (lf 647199) (lf 981901274113589332) (lf 647199) (lf 647199)) (lf 91882494649641645491191824) (lf 1843297) (lf 810731500642664472)) (node (node (lf 99516071190661) (lf 882780299661443080) (lf 99516071190661) (lf 99516071190661)) (lf 12953575599) (lf 1728691) (lf 981870487519576092)) (node (node (lf 86321998758028) (lf 7674611231267590848538) (lf 86321998758028) (lf 86321998758028)) (lf 48933703852041) (lf 3227943) (lf 954862082686779444))) (node (node (node (lf 13221601413) (lf 981890278728876096) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 891817192172601406) (lf 11611234467) (lf 11611234467)) (lf 14698569875) (lf 100064618414134)) (node (node (lf 7600842271574581133446) (lf 119853613351002) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1466531) (lf 7181475939) (lf 864774698184474648)) (node (node (lf 10256632915856673923078) (lf 828753600296828940) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1597507) (lf 17248821441) (lf 864785691287486508)) (node (node (lf 14966841503) (lf 891806189405683744) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 3178821) (lf 981883681927544884))) (node (node (node (lf 9740205138888510980100) (lf 112157300195400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1071971072872398928) (lf 792728653582860428) (lf 792728653582860428)) (lf 14899888278) (lf 9060532296)) (node (node (lf 14026940553) (lf 7674476113383164837896) (lf 14026940553) (lf 14026940553)) (lf 105015777091735) (lf 58830449360938) (lf 918817894384107544)) (node (node (lf 48929945329673) (lf 7674737324360576057356) (lf 48929945329673) (lf 48929945329673)) (lf 46734143692867) (lf 3244301) (lf 918828889097732140)) (node (node (lf 11476967587) (lf 936857579513495584) (lf 11476967587) (lf 11476967587)) (lf 1062963875027648652) (lf 3342673) (lf 954863182198407222)))) (node (node (node (node (lf 1204357) (lf 1008906378935009334) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 999900283486847014) (lf 12148056197) (lf 12148056197)) (lf 16040714439) (lf 774702707851493400)) (node (node (lf 112711552868493) (lf 8265096220299510841420) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 909835982286176326) (lf 12819226795) (lf 12819226795)) (lf 120410617757850) (lf 7517061131)) (node (node (lf 46732801187861) (lf 747672310840082440) (lf 46732801187861) (lf 46732801187861)) (lf 12819259547) (lf 62129789599792) (lf 810733702350274588)) (node (node (lf 18143888236565) (lf 7305793441184017317910) (lf 18143888236565) (lf 18143888236565)) (lf 98531217785703672605851654) (lf 3195163) (lf 819754094939258932))) (node (node (node (lf 2483101701) (lf 8043699256020504772672) (lf 2483101701) (lf 2483101701)) (node (lf 1351817) (lf 882806693846089776) (lf 1351817) (lf 1351817)) (lf 123159329751184) (lf 810742494416699403)) (node (node (lf 1302673) (lf 1008922871877861460) (lf 1302673) (lf 1302673)) (lf 864788446912544912) (lf 53332287299617) (lf 810731503327019032)) (node (node (lf 117108525670533) (lf 891787498916200456) (lf 117108525670533) (lf 117108525670533)) (lf 864796144030826654) (lf 7986798647) (lf 1008892085954936860)) (node (node (lf 4228128799) (lf 101165405241370) (lf 4228128799) (lf 4228128799)) (lf 58829979639883) (lf 3162411) (lf 98963563282484))) (node (node (node (lf 1105927) (lf 1008911876493148224) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1071961177267748926) (lf 26941055131661) (lf 26941055131661)) (lf 48384216547348) (lf 105562176553024)) (node (node (lf 3288473613) (lf 119854284488794) (lf 3288473613) (lf 3288473613)) (lf 3557179412) (lf 15235301538) (lf 954846689523990552)) (node (node (lf 12282159251) (lf 7453250294686092181516) (lf 12282159251) (lf 12282159251)) (lf 5033746499) (lf 3252619) (lf 864785693166534700)) (node (node (lf 53328528777241) (lf 108863999754272) (lf 53328528777241) (lf 53328528777241)) (lf 114912724082885) (lf 3162439) (lf 1008905279691817012))) (node (node (node (lf 684626317392527492) (lf 116554944118856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062946280693858444) (lf 8781532989073698357310) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332287332377) (lf 112157702848523)) (node (node (lf 1812111379) (lf 7305586267904576503816) (lf 1812111379) (lf 1812111379)) (lf 828762948696850582) (lf 62129856929895) (lf 954846691000483864)) (node (node (lf 828746454143238280) (lf 936825694213242892) (lf 828746454143238280) (lf 828746454143238280)) (lf 55531042054213) (lf 3162383) (lf 954857685714108460)) (node (node (lf 12013854883) (lf 7305658340891777351716) (lf 12013854883) (lf 12013854883)) (lf 6376005711) (lf 3277145) (lf 100063074910262))))) (node (node (node (node (node (lf 155653) (lf 8265096208204882935862) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 7674737337554715590692) (lf 1351717) (lf 1351717)) (lf 6375989319) (lf 3318163)) (node (node (lf 614411) (lf 123152013983816) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8191291221909447508030) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 1008926169741606923)) (node (node (lf 10403094675) (lf 693629115311538184) (lf 10403094675) (lf 10403094675)) (lf 12416639129) (lf 7449960551) (lf 981868289167409176)) (node (node (lf 101165338624136) (lf 828753600833699860) (lf 101165338624136) (lf 101165338624136)) (lf 117111747289283) (lf 3326223) (lf 981879283881033772))) (node (node (node (lf 1597575) (lf 100063075139638) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 7453376409769309945894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62128917192781) (lf 1008889888475185176)) (node (node (lf 7526974222789667537028) (lf 981896876469731404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 35737416622125) (lf 15101321435) (lf 7822194189957278826520)) (node (node (lf 117108257235091) (lf 891813890416492552) (lf 117108257235091) (lf 117108257235091)) (lf 12752076954) (lf 974899) (lf 954848888547246108)) (node (node (lf 17594132414476) (lf 8191246163922941165590) (lf 17594132414476) (lf 17594132414476)) (lf 40136939708425) (lf 3244321) (lf 8043645206227906461748))) (node (node (node (lf 4630683653) (lf 8265096213702441074752) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 7305793455477668479024) (lf 1400875) (lf 1400875)) (lf 14698586323) (lf 1008900880973791243)) (node (node (lf 1695883) (lf 116555346919508) (lf 1695883) (lf 1695883)) (lf 12282405043) (lf 141302345490641) (lf 819738701910687768)) (node (node (lf 7822230220957885309074) (lf 7305586270103599759372) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362469408) (lf 7449862207) (lf 810742498040643628)) (node (node (lf 4228112407) (lf 891797394520850458) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3326251) (lf 8265096207105371308084))) (node (node (node (lf 1122439) (lf 105560633278528) (lf 1122439) (lf 1122439)) (node (lf 24741830492172) (lf 936857586492899398) (lf 24741830492172) (lf 24741830492172)) (lf 14295908500) (lf 1008911876090232843)) (node (node (lf 3288604689) (lf 123152819372128) (lf 3288604689) (lf 3288604689)) (lf 99517749035156) (lf 61029808136231) (lf 83569997840408)) (node (node (lf 13745439023113) (lf 909828289194442764) (lf 13745439023113) (lf 13745439023113)) (lf 13624729795) (lf 3211529) (lf 981879282807144492)) (node (node (lf 87046200935750735069642768) (lf 936853181466918944) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114912724033677) (lf 3162443) (lf 98963563528244)))) (node (node (node (node (lf 155659) (lf 954863184077553718) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 7305703377987562766374) (lf 55528894275589) (lf 55528894275589)) (lf 14027448519) (lf 3187075)) (node (node (lf 1663115) (lf 6845923400) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 7674737355146901635140) (lf 4228243495) (lf 4228243495)) (lf 51683154018330) (lf 123152819290119)) (node (node (lf 12013756563) (lf 74772696530952) (lf 12013756563) (lf 12013756563)) (lf 12416622745) (lf 1958062) (lf 83570400722968)) (node (node (lf 10404368998033204142090) (lf 891795194289324054) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 112163408068740) (lf 3326229) (lf 1008900881645305900))) (node (node (node (lf 1335443) (lf 954868679756546112) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 999890383050309670) (lf 819750800901554310) (lf 819750800901554310)) (lf 101553901350691461298487312) (lf 918820090991050763)) (node (node (lf 647185) (lf 112157703045196) (lf 647185) (lf 647185)) (lf 62126769446929) (lf 14967070927) (lf 774702706307989528)) (node (node (lf 86321931657349) (lf 7305793433487435923464) (lf 86321931657349) (lf 86321931657349)) (lf 4362592303) (lf 64877763379250) (lf 8265060165114212745244)) (node (node (lf 86321998758028) (lf 891797393312579610) (lf 86321998758028) (lf 86321998758028)) (lf 48933703852101) (lf 3195173) (lf 864790091615698996))) (node (node (node (lf 13221568645) (lf 954868681635692608) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 936845485422542896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1728707) (lf 98965106786356)) (node (node (lf 1433759) (lf 1008926170144309338) (lf 1433759) (lf 1433759)) (lf 1499315) (lf 17181712592) (lf 7822284261949826400280)) (node (node (lf 1237015) (lf 765688905285763084) (lf 1237015) (lf 1237015)) (lf 140750441922744) (lf 7382745150) (lf 819749696892747820)) (node (node (lf 14966579355) (lf 101166210138144) (lf 14966579355) (lf 14966579355)) (lf 981897982089117834) (lf 3260721) (lf 954862084565925940))) (node (node (node (lf 1122313) (lf 1008918473160097864) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 111063023157322) (lf 97318390243469) (lf 97318390243469)) (lf 14967005335) (lf 123151745351687)) (node (node (lf 11879456909) (lf 828739306377019400) (lf 11879456909) (lf 11879456909)) (lf 531458844581576742) (lf 60480320979018) (lf 8265060162915189489688)) (node (node (lf 48929945346057) (lf 7305793435686459179020) (lf 48929945346057) (lf 48929945346057)) (lf 15235375299) (lf 3326217) (lf 94565114118188)) (node (node (lf 2617548835) (lf 936856480001851424) (lf 2617548835) (lf 2617548835)) (lf 936861435992506508) (lf 3211601) (lf 864791190724673590)))) (node (node (node (node (lf 548899) (lf 981884781439172662) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 909828290939273254) (lf 12148056227) (lf 12148056227)) (lf 14966972619) (lf 112159246352395)) (node (node (lf 81000834017446539126980612) (lf 7517028424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 909834882774548548) (lf 12819243183) (lf 12819243183)) (lf 122060489244874) (lf 7517011979)) (node (node (lf 29139004497941) (lf 828753600028393480) (lf 29139004497941) (lf 29139004497941)) (lf 12953526425) (lf 62129856716849) (lf 810733699665920028)) (node (node (lf 14698111123) (lf 891813891356016662) (lf 14698111123) (lf 14698111123)) (lf 1630279) (lf 3277079) (lf 819754093060210740))) (node (node (node (lf 1089541) (lf 105560230395968) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 882798991359115306) (lf 11879620745) (lf 11879620745)) (lf 1008921229322190992) (lf 85769020735499)) (node (node (lf 81605370723245044590002182) (lf 981901274516242516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11216124835161333678096) (lf 53332690018385) (lf 7822230218754297856024)) (node (node (lf 117108257235077) (lf 8781532959386884407304) (lf 117108257235077) (lf 117108257235077)) (lf 12953575583) (lf 15168323762) (lf 981870487788011548)) (node (node (lf 10537304204) (lf 7305703371390492999706) (lf 10537304204) (lf 10537304204)) (lf 396360752573235268) (lf 3260711) (lf 98962757976116))) (node (node (node (lf 11074183301) (lf 981890278997311552) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 936853188446388286) (lf 783720904639398026) (lf 783720904639398026)) (lf 1744981) (lf 100063074762759)) (node (node (lf 1187857) (lf 119853881786458) (lf 1187857) (lf 1187857)) (lf 1466515) (lf 6778806339) (lf 864774698452910104)) (node (node (lf 10268893331) (lf 7305658327697637818380) (lf 10268893331) (lf 10268893331)) (lf 4765294659) (lf 3162371) (lf 7527136367765052981292)) (node (node (lf 35736342749213) (lf 891809487940616224) (lf 35736342749213) (lf 35736342749213)) (lf 42336231399437) (lf 3195205) (lf 981883682330198068))) (node (node (node (lf 9740205143286557491204) (lf 112157702848584) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062946280693907620) (lf 122058139484248) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14094483606) (lf 9060565064)) (node (node (lf 14027202705) (lf 630578720528236552) (lf 14027202705) (lf 14027202705)) (lf 105015642841239) (lf 15906480301) (lf 8043735262827291246616)) (node (node (lf 48930482233353) (lf 891789697939456012) (lf 48930482233353) (lf 48930482233353)) (lf 55530505150531) (lf 3260685) (lf 918828889500385324)) (node (node (lf 12013838499) (lf 108857557303328) (lf 12013838499) (lf 12013838499)) (lf 1695823) (lf 3178841) (lf 981884780365283382)))) (node (node (node (node (lf 1335429) (lf 1008906379203444790) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 1071957877524906022) (lf 99517413499013) (lf 99517413499013)) (lf 16040845519) (lf 774702701744422923)) (node (node (lf 95118293049477) (lf 954875278705459276) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 936857580050448454) (lf 16040452267) (lf 16040452267)) (lf 1826911) (lf 6715317487938654404632)) (node (node (lf 83417800140907063963435012) (lf 7231916385199915925512) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819194011) (lf 62129789599792) (lf 7822239228152575868956)) (node (node (lf 18143888236557) (lf 882787996242837526) (lf 18143888236557) (lf 18143888236557)) (lf 12027736546106405347334) (lf 3244315) (lf 819754095341912116))) (node (node (node (lf 4630585349) (lf 918839883811356736) (lf 4630585349) (lf 4630585349)) (node (lf 1515697) (lf 891813893100847152) (lf 1515697) (lf 1515697)) (lf 123159329734800) (lf 819749699241558060)) (node (node (lf 1433745) (lf 1008922872280514644) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 53332622901328) (lf 819738699897421848)) (node (node (lf 117110136348821) (lf 909801897425715208) (lf 117110136348821) (lf 117110136348821)) (lf 1581121) (lf 2105529) (lf 85768752889884)) (node (node (lf 6375612447) (lf 7674701303260138422298) (lf 6375612447) (lf 6375612447)) (lf 58829979607107) (lf 3195179) (lf 7822338320538517733428))) (node (node (node (lf 73735) (lf 1008911876761583680) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 891820490707484740) (lf 24741897609229) (lf 24741897609229)) (lf 46734747664404) (lf 918839882200645643)) (node (node (lf 5435957261) (lf 123152148234336) (lf 5435957261) (lf 5435957261)) (lf 29140413874196) (lf 6778798148) (lf 981868287690866712)) (node (node (lf 12282224791) (lf 765688908372852748) (lf 12282224791) (lf 12282224791)) (lf 13356277955) (lf 3260675) (lf 864785693569187884)) (node (node (lf 35736342732817) (lf 114361557975072) (lf 35736342732817) (lf 35736342732817)) (lf 130306155323595) (lf 3211591) (lf 1008905280094470196))) (node (node (node (lf 1138699) (lf 116555346772040) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 7453376422963449479230) (lf 1433647) (lf 1433647)) (lf 48933972287513) (lf 1008922871206674439)) (node (node (lf 5570207763) (lf 7674521149379438624776) (lf 5570207763) (lf 5570207763)) (lf 855785096552431766) (lf 7584211051) (lf 954846691403137048)) (node (node (lf 84122707067016) (lf 999876089399148556) (lf 84122707067016) (lf 84122707067016)) (lf 55531042086981) (lf 3211535) (lf 954857686116761644)) (node (node (lf 15235080355) (lf 891813892295540772) (lf 15235080355) (lf 15235080355)) (lf 7449747535) (lf 3342681) (lf 7822338321638029361206))))) (node (node (node (node (node (lf 286725) (lf 954863183272247350) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 999889283538681892) (lf 29140078338083) (lf 29140078338083)) (lf 7449731143) (lf 3342687)) (node (node (lf 1155211) (lf 123152148201544) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 999903577189843006) (lf 3154468903) (lf 3154468903)) (lf 52232909840411) (lf 119853881704459)) (node (node (lf 14161191059) (lf 101164196823048) (lf 14161191059) (lf 14161191059)) (lf 1515703) (lf 7449927759) (lf 1008889886529028120)) (node (node (lf 1269787) (lf 936849887495585812) (lf 1269787) (lf 1269787)) (lf 117111747289221) (lf 3178773) (lf 981879284283686956))) (node (node (node (lf 1204363) (lf 100063075156022) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 7674737338654227218470) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62128917192777) (lf 83571944243224)) (node (node (lf 7527046280383705464964) (lf 1008918473428697164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 62126769446959) (lf 123710025195727) (lf 8043555118842196099096)) (node (node (lf 99516339626131) (lf 936849886690279432) (lf 99516339626131) (lf 99516339626131)) (lf 11946770586) (lf 811091) (lf 1008892084880998428)) (node (node (lf 15944663597068) (lf 936831191771381782) (lf 15944663597068) (lf 15944663597068)) (lf 48933703852103) (lf 3277089) (lf 8265006135112823734324))) (node (node (node (lf 4630814725) (lf 954868680830386240) (lf 4630814725) (lf 4630814725)) (node (lf 25841543503907) (lf 882802289893998640) (lf 25841543503907) (lf 25841543503907)) (lf 14295916739) (lf 94565113888779)) (node (node (lf 1302663) (lf 116555749572692) (lf 1302663) (lf 1302663)) (lf 1482931) (lf 140752589668560) (lf 819738702179123224)) (node (node (lf 7822230218758660702340) (lf 828747003226963980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 141300197744817) (lf 7919747166) (lf 819749695013699628)) (node (node (lf 6375596055) (lf 7674755346455666966554) (lf 6375596055) (lf 6375596055)) (lf 927853687049044106) (lf 3178801) (lf 954862083760619572))) (node (node (node (lf 1237127) (lf 105560633294912) (lf 1237127) (lf 1237127)) (node (lf 26391299260428) (lf 108863999901766) (lf 26391299260428) (lf 26391299260428)) (lf 117112082825364) (lf 105560230330379)) (node (node (lf 5436088337) (lf 7114375268) (lf 5436088337) (lf 5436088337)) (lf 101167217803412) (lf 531485236082262086) (lf 83570400493592)) (node (node (lf 48929945346069) (lf 936849886958714892) (lf 48929945346069) (lf 48929945346069)) (lf 14161600707) (lf 3227913) (lf 1008900880974020652)) (node (node (lf 87046201075363972919820304) (lf 104459510726688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 130306155323533) (lf 3195211) (lf 98963563561012)))) (node (node (node (node (lf 548875) (lf 8265123229802647207990) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 855785095410728998) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14966989007) (lf 3219847)) (node (node (lf 1155085) (lf 7114358856) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 891820484265033796) (lf 7449468967) (lf 7449468967)) (lf 50033282596890) (lf 123152819290123)) (node (node (lf 14161240211) (lf 6272631650169745866760) (lf 14161240211) (lf 14161240211)) (lf 1515701) (lf 16040706222) (lf 83569998086168)) (node (node (lf 10671595675) (lf 828753600967917590) (lf 10671595675) (lf 10671595675)) (lf 116561454579844) (lf 3162391) (lf 94565114347564))) (node (node (node (lf 1597587) (lf 981890277923422272) (lf 1597587) (lf 1597587)) (node (lf 1450151) (lf 7305703380186586021930) (lf 1450151) (lf 1450151)) (lf 101553901350691461298454544) (lf 954848888546885643)) (node (node (lf 385031) (lf 112157703094348) (lf 385031) (lf 385031)) (lf 11215908654132681342992) (lf 14967070879) (lf 6715425574329711493144)) (node (node (lf 99516339658901) (lf 7453367386077380771848) (lf 99516339658901) (lf 99516339658901)) (lf 4362592287) (lf 1859795) (lf 918820093407363100)) (node (node (lf 10537353364) (lf 828753601236353050) (lf 10537353364) (lf 10537353364)) (lf 44535120437257) (lf 3162407) (lf 864790092018352180))) (node (node (node (lf 10000375941) (lf 8265123235300205346880) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 999895880608448560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1728659) (lf 98963160465419)) (node (node (lf 1695903) (lf 1008926170412744794) (lf 1695903) (lf 1695903)) (lf 12282388643) (lf 1859683) (lf 8043645190834743672856)) (node (node (lf 84022336846697872777953286) (lf 101164465258508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 140750441922736) (lf 2105569) (lf 819749697295401004)) (node (node (lf 12819095703) (lf 891803990382395424) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 3309873) (lf 981883681524891700))) (node (node (node (lf 9739988966106397196292) (lf 112156897542216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 114361558040656) (lf 130304007577741) (lf 130304007577741)) (lf 14966907031) (lf 123151745351691)) (node (node (lf 14026940557) (lf 7231754255613330292744) (lf 14026940557) (lf 14026940557)) (lf 531458844581576726) (lf 60480320978986) (lf 918817893578801176)) (node (node (lf 18143619751945) (lf 882782498684698636) (lf 18143619751945) (lf 18143619751945)) (lf 8338874188302428700867) (lf 3178765) (lf 94565516771372)) (node (node (lf 2885984291) (lf 107758045659168) (lf 2885984291) (lf 2885984291)) (lf 1062963875027697804) (lf 3244369) (lf 864791190858891318)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884781841825846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 936849888703545382) (lf 99517413499043) (lf 99517413499043)) (lf 16040714443) (lf 123154362793995)) (node (node (lf 81000834017453136398098442) (lf 7517061192) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 936856480538820676) (lf 16040468655) (lf 16040468655)) (lf 122060489244826) (lf 7114375179)) (node (node (lf 46731190542357) (lf 7231871349203642138632) (lf 46731190542357) (lf 46731190542357)) (lf 1515673) (lf 7584202832) (lf 7822230220953321111580)) (node (node (lf 8043492070650799079562) (lf 936849887629803542) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 56630151028807) (lf 3293463) (lf 7822239241346715402292))) (node (node (node (lf 872488965) (lf 105560633049152) (lf 872488965) (lf 872488965)) (node (lf 1450149) (lf 7453376411968333201450) (lf 1450149) (lf 1450149)) (lf 114912791199888) (lf 85769423388683)) (node (node (lf 1187979) (lf 1008922871475208276) (lf 1187979) (lf 1187979)) (lf 12953460909) (lf 53332690018337) (lf 8264952076524132401176)) (node (node (lf 117110136316053) (lf 7453376393276635529224) (lf 117110136316053) (lf 117110136316053)) (lf 12819292335) (lf 974951) (lf 981870488190664732)) (node (node (lf 2214846491) (lf 891813891624452122) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 3309863) (lf 98962892193844))) (node (node (node (lf 13221666949) (lf 981890279399964736) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 104465953390654) (lf 1417261) (lf 1417261)) (lf 48933972254741) (lf 100063074762763)) (node (node (lf 1140957193) (lf 119854284439642) (lf 1140957193) (lf 1140957193)) (lf 1482805) (lf 6778806307) (lf 864774698855563288)) (node (node (lf 10671562903) (lf 7453232280287582666764) (lf 10671562903) (lf 10671562903)) (lf 5033730115) (lf 3195139) (lf 7822284272944942678060)) (node (node (lf 53330676293663) (lf 104465953177632) (lf 53330676293663) (lf 53330676293663)) (lf 44535388872717) (lf 3227973) (lf 1008905279289163828))) (node (node (node (lf 9740205143287027277830) (lf 981901273039798344) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693907596) (lf 130854232637528) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14899789974) (lf 9060614216)) (node (node (lf 1204243) (lf 828744803935240200) (lf 1204243) (lf 1204243)) (lf 855785096552530086) (lf 15906472108) (lf 8265096191712208519192)) (node (node (lf 84122774184073) (lf 8191264172823892541452) (lf 84122774184073) (lf 84122774184073)) (lf 46734412161093) (lf 3293453) (lf 8043735273822407524396)) (node (node (lf 15235063971) (lf 114355115524128) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 3211609) (lf 100062269603894)))) (node (node (node (node (lf 1597573) (lf 1008906379606097974) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 7305766428382346068006) (lf 810742502000967812) (lf 810742502000967812)) (lf 1712209) (lf 83571943997464)) (node (node (lf 112710479093893) (lf 8265123241897275113548) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 999910174259609674) (lf 12819226791) (lf 12819226791)) (lf 6510338139) (lf 7822122132363240767512)) (node (node (lf 83418980732527781374738436) (lf 7305703361494888349704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12013887643) (lf 7583957040) (lf 8043600157037493141532)) (node (node (lf 15944730714125) (lf 7453376400973216923670) (lf 15944730714125) (lf 15944730714125)) (lf 113263053914246) (lf 3277083) (lf 819754095744565300))) (node (node (node (lf 1409392645) (lf 918839884214009920) (lf 1409392645) (lf 1409392645)) (node (lf 1450121) (lf 936849889374634032) (lf 1450121) (lf 1450121)) (lf 1728595) (lf 819749693805658123)) (node (node (lf 1695889) (lf 116555078467668) (lf 1695889) (lf 1695889)) (lf 3691421747) (lf 53332622901280) (lf 7822239225953552613400)) (node (node (lf 117110136283269) (lf 936823495189987336) (lf 117110136283269) (lf 117110136283269)) (lf 35738356162593) (lf 2097336) (lf 810742495758942252)) (node (node (lf 2080595991) (lf 7305793443383040573466) (lf 2080595991) (lf 2080595991)) (lf 99739700883462732043010058) (lf 3244331) (lf 8265060178308352278580))) (node (node (node (lf 188423) (lf 1008911877164236864) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 936856486981271620) (lf 26941055082509) (lf 26941055082509)) (lf 48384216432660) (lf 954868679756480519)) (node (node (lf 2214731785) (lf 123152416669792) (lf 2214731785) (lf 2214731785)) (lf 3557064724) (lf 6778798116) (lf 1008889885857742872)) (node (node (lf 6715326495144419672198) (lf 8191120057635816423436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 13624713411) (lf 3318163) (lf 864785693971841068)) (node (node (lf 53330676293661) (lf 12348751904) (lf 53330676293661) (lf 53330676293661)) (lf 114912724082829) (lf 3227975) (lf 98962892423220))) (node (node (node (lf 106507) (lf 116555749425224) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 7674737351848366751806) (lf 3288719403) (lf 3288719403)) (lf 53332287234073) (lf 1008922871206674443)) (node (node (lf 1812127763) (lf 675614716802023432) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 7584211047) (lf 8265123213309972791320)) (node (node (lf 101165338640532) (lf 828747003763834900) (lf 101165338640532) (lf 101165338640532)) (lf 55531042021381) (lf 3244303) (lf 954857686519414828)) (node (node (lf 12013887651) (lf 936849888569327652) (lf 12013887651) (lf 12013887651)) (lf 5302214727) (lf 3162463) (lf 8043699250522946633782))))))
set_option maxRecDepth 524288 in
private def p19365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fa5cbc33b172b0b341934b49852a074c5a44b9383a60a825c8c4bb08512e3e1aa83989643073c0338b20971b07940498b8b8ae2168a5c4cb3d071d2b1620e8b7085430a845624b878b1615ca5c2cb1f03c9170e07281a1007e170a5c1c3d70125170e12d85c29703158c5bfc58f16cd2df625d81e496f705442ca801696f300c41c64b7780120e62595c4b703ca2cac0a84b758af62c1259cc57b16712dce22b811e96e30a842884b2f84ae029a57fcb2f15fd2dbe0fa821e96db159c039439b86aa0e6a5b5c3e7014d2da6081815e96cf06fc07f815096cb17ac2144b6386520d0a5b0c56700dd2d7e07783e5014d2d761ae838e969f158c2c786088b8702442e1824a9683164c0a84b3d86c60d8429a4b3585420cea597c5630b1e05422e4c0db0082097c2e4424f81f6093a58bc257079e029a03bc05d00ed172603f85c8962b01fc58a4af580c22bd2588c0d9162d2c361ff8b10961706e4585424f8512093a307c0e31681165e1fd85968b6f0a0c2db460d80fe2cba305c1b9169d18260dc8b348b9f06e42e7460787f22cf22fec287161901ce02e807280df0174037407580ba01d2038c05d00e108960308224812b01fc04a424b8106092a0c5c08103150e6e031839a812301fc04843c1810a0f021ccc06307310e76031839c831b02040c6415180be05420a9c05f02a5053e02f814e877f02141df409380fe024a04bc07f012d0936041824c8ab3182c2ac45f98c1617e22c5c60b0b1515ee306857a8aab18342aa45e58c1a17922e8c5d10c0d17ee2e885fc8be717442f945d98ba217622eac6090bf5169e30485a68aaf183c2ab45ad8c1e17522aec60f0b59005e2ae80168ab3156400b45578aae005a2aac555002d06260db8188887b022c21e429981160a62557c0f3155d0f1604683c4814f021c05343c7811a0f1a1e5c08d079508b6034822c84ab022c12a439f80d60e7a0afc06702bd01ee032807a814b021c05240a3810e028a087c089021d065e0448196954b01a45524b2185422c825adc17503c9062604080fb0336062203bc4bb076601da5acc3e5086d2c6e0708b1a96af13d413a4b558506039419f82ae849f020c0e0824f0311167e27a83ea849f167c1274b5389621706225849a8b3f17042cf45e98ba217a25a8c07f01b6097c0208090969f03e40b1814e969b00c41c84aad809a2ab25a5c5390a59144e14e8512844f018411345818a6e151a05ac58101692d2607a840f01a52cde00b8b370ae52c5658a8094968f0cfc0f14b458bb6158a588c05d010a2c4459d4b438bba179e30785e68527022c14980d2879302341e443cd811a0f325a0c3af085101de03b8b1f03d1001e1758006967f159c2df4b3b87ee01741ad8b3a967b017459dc3a907352ce62f5842a8b0b161405a4b378c16156259ac05d02d2054255dc4b915752cce2b385ee8af715ec05a4af595ea089a302c05d0c092cc606f8aff80ba01da302c03b00dd173e0b480df0502001a2dbc33f0569165e25c842e800f01742cb86050b6e0894008800715fd165e02e856b0b2e173a581c0b5160607a22ebc60b0bad178e2e885e2962b2c5405a457d8afa02d255dc0b5085e2aec2bd4b2f80ba035c0488071165b159c2b9424981060922595c5930b49170630485c0965317cc2e885788b87170c30285769633021c076826d163115862b085f28b07160c05a4b2782c60b6a592c2a11647104428745898b12183c2b24b218822034a589c0eb16250bce03381cf05e6057a2ddc60d0b7516ce30585b2963f16942b3c60b0acd2c6e0308b1a963b08e413a4b1b807201ba2b8c60f0ae12bce57982b0963301440514b0d810601840f88b0d049616c42dec60f0b792c5e0db819d016a024c58ac57b0c1a15ba589c0870092028a588c5e30ac302d42b085848aff15fc05a4b0f816a0e6c2bf85df8c16177a586c1f1044d173e0378005029d172604882af0ae2183c2e445938c16164a2afc55f0b9d163e306858e9603017c5804b0b80be00ec06f8169161301bc578c0b515e2158a583c5db0b4116be30685ae8b37183c2cd45db8c1a176a582c5a103c92c0e57885a0960303fc2adc0b50afe156c2c9815095ff053c037858f0c1a158a57ec5a315f7183c2c44ac7811a2b1a57cc55f0b6d2bde26984ec95eb16dc05a855f0b052bce05a85c715e318342bd4aef846e0d42576c5370a912bae0fd81fd0a692ba60ac82fa95cf0a8c1a04ae58aa20c0c29f4ae38a6e152a570c1f5006504f6221813c95bf110424543118a72152a097c12f06212b760f08342827b04f42324311858e0c441714adb88862b66098846495af077c1a14137858e04dc1714ad58aa20c4c29f4ad386460c941698254887b080414e825485330a6412a4433886602fc21e4ad18a720cac1764acf86460c9c04581f30536095255cc36515712b36046841306ca0f32565c0bb017e12c22cac6090b292b2616382e083eb07d40fb8534958f10541e64ac5883a034a561c3f708592b0624f84c08bff18342ff4abf881e10ea55ec4290bb62aee30685ea9573023420983c4956f13142a14ab5881e10ec05d84b0955702341af8aaa95671034558c06b06ba0e7a557c40d08752ab603280f300f52aae1ed840b07892aa627a8542821f043c0cb4449888e11240194aa78556147a552c1f9053208b2551c2ab04c1) (ReplayFast.packedGroup 6 0x28cc2a1493d847a29821eec61b076a322c2a789f507560e9406580c9017201a4033805b0046150c519899d14462edc1ee80e1050227bc21b8a9503720f3c27a83e707fe09544b7893d146927d61d583a50752293c54b43b59916153c266861b00ce01ac4fb89a313ea05a406f8a6719360ed4547803d00de019c03589a313ea06e40b480df00d228a406480c70ad2169c0f4833d047a292c2e7833f05d22a021dac9f7083e0dc41da49f78c3601ac1d889f714ba293e6478c90949b13fc5344a33819602e41f1843693ef186c1d88c8b0a9e326c035892f13d627dc11e8bb893ef01ac033899b037205a406f8069144202e406584370b9e0ba41758a7913ee0cf40f485430b4a0f9c2b38b9b12d927de035806914420a0405c80cb086e0f3c06480c700b6008c59a8a930a860f7427a83e7151609544b68403146624f601b8c9e925f02e40658ca1086d24761d483ab122613145268a6e922729d411e8a4e9223154c06480c700ce13144fb89a70b9e0ba4175833b1505186e645861b121f153c266490980d601944928929074e249a30dcc8b183a131429f861b0c7123be12f8af28c7302e406584368c37322c60e806700ca328411c861b11fe243448989330372011c11e892101ca2adc034806512360a04035893b079e032402d802307ba13d41f3893d04aa23d41ff8ca28c37322c60e8ca104721314064806b00ce019401188ef11f6242c0b5823d123e150c27a83e704aa23c4487861b061a18e2477c06700ca0e8c47c8909037208f448e80e5156e01940348917050224441e780c900b6008c1ee84f507ce24bc12a88ef07fe243c0208b149947243c58a4ca187c6322c31ecab7183918e631c8305188a18f2487c25b04be243a64fc25b16290f7606580b907ba10da4f6c9eb075227b264ecbe11921326e2598c8a982f14bc23a4b1181022c42526c23d14992e1e60b8092935b06845c34949929226b40cf8950929306840cd8948930701ac033898d02ca260a540c33b1501326624984b0992f13d405083f2990307b46404c9586b60efa580c1bf16012e1e0498b87023d324e2b185db07312ef65de80929923009400c838e991f01ac033844308e9322e6458c1c991b14dc27f85469917032c063806b00ce12c4225847499130cac1884c8781f2156a642c0cb017210ea641c5690bc20ea41cc800900e132061408af4840714bc299820298ff0b341914c7d86aa0e8c1cc4c7b83da31e6147822696db10a45b685ee98ef0124075807a98eb106c1cf4c7387c231c61af83c498df0a1406d857e86db11341b6853498db02e405b835f00ae00ca635c49315713196632853498d3028427a83ee98cf07641a14c65882e0db41e34c63888614d2630c3070a7d317e1bd8c5d89a6137262dc4890a4e13b262cc4d109b92fa65f482da8913127c2444c5789f61364276427789ea028413b4c5586560d0a52dc4ff14b5314e1a582a30a3131465048a1509d62872627c11105b931361be84e29897108c28b4c49811a022424c4c47884e145a4bfc37d09b925064c0897f033a2502621c2bf1885311615f82da9887045416d4c4188f6110422d4c3f822206ca61ec44108f6046422d4c3b862e14fa61cc4d309bd30de21d83ee986b127c2454c33811a02242e04c31810e02240d84c2f883e147a616c5510a7d080602980a683ff07fc1008534985714d410083268aab01840f6855485cf07b4107413382660b9a614c0ed04d2029a613c37b09c530760338c1c984b134c2704c2385560d0228dc2ab0a3530861ad83ff07562d165a28398983f120c2fd856c983b01ac23b4c1b806e0f4c0494c1989d60f0260bcb610ae52cb6596809096e701145b94c1581160a6c0694c138762115c24045898762115c2c4807098230a5419d45898b12047a2adc05f0ab52cfe59f8248981f096c0f8c1f10491303602c8032981709fc0f7825904950ad628a82b49813104c5fb4c0789de0ca4602c2450641300e2908546980303b40534bff86620b341904bfd89a2137a0a5c21905c105160a5801b02892fee27e854897f30a6c19d4699888a118a34bc08501061a5c2788698887303bc21c4bf786ca0e7a1a8c4cd09960d445a4834c97eb153c2a14bf380fe020c1c9c20b04c90e261c4801f07252fc607780a697df014c1f0835f07152fb615f82d897d711142324be98a5213725f3c2c7064d2f9603f808304c52f8e05081b485df0afc19582ee97c3110c2324bdf82b20be2278c4fd09e12f761b8846297b705642394bd98326125a5ebc49f09192f56040808517852f4e222849497a3064c5e7c44b092d098e1558262979b046c0d34bcb83e609525e4c08500fe2f225e2c08501062f1215bc2b706952f2621283d8978f020403f81a583be06925e2c4d309e52f0e220848e97830214201857a977f014c0524bbd8ae217725ddc1a101212d165a2807097732edc52583b114892ede1d283ab148d25c64bc84e512e12ed602480a4976713d41f844918922043a287c0bf017a143a5c5c091171607925d8c1c902f305e40af414f838a0bac0a74baf8896129424a4bad830a057a5d5c0dd00860f5c04a4ba9814206c21b3c36906ce14d25d3c40d073d2dae221846284df09bc5b54ba587f615ea5d1c07117432cb40494b9f83a2057a582c58f16092e7626884e0973700dc0374b998516)) (q (ReplayFast.packedGroup 6 0x2f1432346238a8214fa310cbc50cf1186e042808309e1186632886970c9e021462b412188ae0482007c00f0731185e16383228c2b09645aa4611882e144a159c5ef0a2a0a142bf842f0856075c1e78b2f0565182e27f84fd1125131601b84c48543019407582a08aab03ac5da452d8096040c0bb81428a1b111424b450b86ae0f441df429983f20a62262c0d7165a01ba179c41519310bc608482f282f3040c178817887bb073c19d43b58a160344286439784d2014c051428786aa0fe45d585730447177c1cc417b809a01ea0b2c2bf0a5900962728c78800f019c003802502ca0eac1d489a7190a019c012800702ca0eac1d489a7074a26745198909156e26a20b2c06700ca23fc1d383a311fa24bc47c40cb82222f82064c493032d02e60dc822280d701fc0428956804b322c003806b07520eac01280691456242455084cd000e0ea41d589111239009664583b500d6059400383a5075603e4088806700ca05f4484802517c21294310862300b7110422c4025800e0eac1d283b502222a6401280b9000e0ed401c83ab00b601a4516897d153e244c03f835b1636158c2aa8239140d01ae003817b07460e9c032806b12620ed40888c9c80d70ed40bd800702ce0444035806700ca05f423b8c8b098a25bc1d180cb019201a403289170c4e1394288893482f70ed4003811100ce01940bd817d050e0e5c313428782f601941da811100ce05f4308890d00b606e40348065123603e411e89210502088e072855a82f701941da81631219016e1da806500b605ec0b28167125105ee003806700ca23dc1d5899880b70f74032805b000e05ec49e892882f718e41e783b500ca016c05c88ed007e019c47b80f9120e06e447d8b410ae502e606580b916b1016e02d80d7000e0e941d580cb01720f7421b896907ca298202dc3b5007201bc14385630b1e15941da8039000e0eac088806900ce019402d817b0c2218544ef89991432009430581b901f229b41ff835b044518561da80670ac6163c00383a913ba265c302c1b90b9f03e40a842238446155a1b9c1c702a1088e111857a850f001c1d283ab14c10096012801903e30f6c555814f97d60e2a010c2ab0689001e035800713b6008411e89d480430ed40358067000e263407c8069139e276c088862513062c6c14085630b76163c0a789e3004207c44a88949063a303c4e941f1876a1894003806b13b600840cc8067131a03e4088898300d2273c58d85630b1e053c2b5855f0502038405c80190146095c1a182ae804301ac033898d01f204444c18069139e2c6c2b1856515f615c40708039023e115401089f303e227ac1bb83730126254411c89cb0aaa021430a83df13e107c6035802500320e2c1e783e501262542010c06b004a006420f83af071e27b2003c62500d6019c30c8007004206e44d083b31345008631283b502de037c01c8c9b1469001e30c8625076a05bc06f80b900d601a40338019033206840cd8021144e26844b989c30372028c12b8007163209a45028a390c0a07b41438b3e800f019c03589a100d2289c524891f1636001c2b18a7f0b760c740f88a3880430ed40d081990c4a05bc06f806b017201a4033805b00320ebc31e8021132a26444a2899b014a028c1f08257047a267c4c9891f010a0fdc58d85630ad615ec2af80c783aa0aba010c199076a18941d7863d034201ac05c806900320084509895514420294051823d07c20fa45068a25010a0fdc063890b063a27ec50f82831615031e11e8b1c80430ed407c81990c4a0ebc31e81a102de01ac0108963047a25845a78b1a8043186431283b5004208f41ee4021926e247c05c8019014a028c27a80c70042065c0dc83af02de037c03583e10926291454885430b9e12e41fd800705d2246453c861b0c2d24de48f81b9076605bc06f806b126e24641fb8a9a926f020c0428a37063a001c53e491f80d60a04146828714860c745174919837205bc06f803900b62c2231ec19b033205bc06f806b017201a4033805b003225244d889b7131626fc05281b907c2270411e808507ee26d458d828115e1186648c81b900ce01ac0de89a50c4a0ed40b780650222321455b863d02fa292c0da86189233032c05c843b0c4a0ed40b780df007224645b085a4923312cc31283b502de037c0f2863d80d60ed43128919034218f4519896d076225d248cc19b0332031c05c8021003202941f283df12322ebc0cb491980d626fc1d889c48c4b01ac03283b5124a189449d48fb834223ea485c0b9003209ac05148fb81b2024a312ca7508f2242c032806b00ce23ec0b38111018e00840be8a810c4a240423b84a5032d242e53a845500d6019422b892d00ce23ec0b380f9121604440da490b804a00641c5806900d6019448c806711f62fbc1f28937127202141fb823d123e0a04074855b0372242a540c06500d6019c47d81670222242c0be819b0c3129d6032806b00ce23ec0b3811102fa2f843104a4f8b1616724d6c03f01b226b2525c0cb01720f9c21b4a35970a01ba514c25f012927de2b0842c8ba316142e884a2844b07b411249f589fe139a4f7c4ff06562bb249ec3ab0746248a484c49d1839186e06480c70aa60cea1eec06b12120f741d583a914dd0f7653383b314c90ed6645861b076a0ea41d583dd127a08f4537493d874a0eac2a7893d12df) (ReplayFast.packedGroup 6 0x93e1638a3511b106ce12782630a52127c0d98267191232343a782cd09861df449e81870e1e2a42261cadb0985099e2a38528836714a424f8263049e0aac6448c8d0a8e185c56d88c5127a061c387879d04162a8c1338245011e06ca387c2cd06122ba414c83268c2f127c64684c38e1e130c4494547893e134c27e854d1466151a294c49b0c2e14a23adc47b0dbb046448e461784c6093c24d8a9f0fa6082c5f68aa3102a146e12282cd06420ca46114263849e126c097813d0a42127c131851b0c2e2c6c3554617849e04f424d812f0a42098c5a5851b8efa13f4623876284c704bc163802103c2146c131893c8a37127c64486fb0d7e23ec180851b040a0b82290c5210a531e1427e8c470ec9148626b802103c21c0c62f86dc89af22cc27e8c4710ed093e24d8617025e2b6c5cd875b093e04bc0cc89f516961eb4105893d030e137c290852909ae152c16e824f09592e6e3ac885513621e9230bc6170eba13f462387528c2f185c24d882f13ea2e6c3d68c3d0da92e6e24d8617105e27d45a5c4d309fa26de24f854d127a13bc19489b693eb2d2c3d689f510952d2e27e8c4713621e8230bc13d093620bc24f8a9b0c2e1b5423d8bad1069185e09e849b105e127c54d84fd0c2e153254dc84b09fa311c416482f90aa13f4623882e8a370edc1558267011e2a8c61284eb06e22e6c28d41b3864e06cc15e8c4e84c7061c19381b1048a023c1314a21840a2d2a257c4fd170912b61058a208937064c5dc8c3317a2112c25784ad09362edc1e382cd003e2a6c05e80a703612ee60c98c330896126c64583c3176e0b4c04f81b0976f30ac4f64769861214fa354c76909861aa23adc75d0eb61d5a5dac20b17630b6429484de975b109c25e4b9b883e0fb25c5c47908f61b2a3adc75318be1d6a261c42709852e1626984ee97071d644d8885095232a444f64b6d84160b625b1c1e116c52d863fc876d134e1ee25adc11918892d3e1be805a96970c3c5644b3f90d2109441f4b1b88f62c6a59ac44d0a692cbe20583c8965b061c49e4617927a061c1948616965704441714b1d95f6177258dc1e1097d29fe53f874896331094210887e961b014c0d94b0b8842130a584c4fd13192bf61938bf906452b4e1558aa70a32109c3054a91803a00b45484aa185520a9405a4a9f855613f428c4a9b86762b4a28ec2ab084a13f428e4a99882a0f1a54ac425154d2a4e2128a2a9523051c0d749eb818227aa545c087011a02dc0628c368c3f001c30f4a8785a60c82542c089005227b2541c425084e1ec2540c4d909f613ba53fc4fd14fb14e42a34a79830e2b3a53ac323064a022c16949e98112022c19249e7832227b24f2c9e5150a12ec4f449e5896e12d44f242d593ce2a0c25c8a8685a70b4c16a8032879b0f341f84a4b87e203bc21d4a498f1a308c42e443d864210f429a4a45823e2bf40f24a4386be0f1a51cc3b9091128de1dc88fa898711fc2614a3589b214146038aec9467148c19484ef091626de12289b6945f0af416c4a2d876a29ca515c4fd0a2d26fe4df82d8945313fc28b4a27859a30124f5c0cd03a62b4a244c49f17ae12240c385270a4613cc2a5824513d5289627e84ed0a4215224dac2ab1369288616e8265011e30fa28fc4250a3d287e27f8a0d85561462503c78511aa269c40a4a05809e028a4fdcbed103927d610580cb05bd27c614c832093db0c9c191829b04a927ae194832493a7134c22189d293c70b346314445888a118c5f5835f13ab015c1c649d397ba13724e7c32b06810cd60698255066a0c824e5c33b0641270623c837b08b116062828580937f0af419049b7830e0c92198c37d13350c0e1668bff06620c0c14c82f6936b0d1413381a105bd130e0f084c29363082c61c49a9857e2d2a4d3c20b17d926960c981b09347001c32949a183be31524cfc205054609d24cec4d312fd266e295845c93330d9420983c6932b102c21d43cd879a102c1f94993819e0cea32dc0070cb526462268032931b14e419585489317061c0d8452f8a5e11c24c1c1c90212065a4bec32b0f390dae1b5847092df0ca42a4496d919213fc46249638f420cac3ca496189fa141444a495589fa1414471495189fa14144634949889e14d24a2c0e9167124f62208c34869f0a4c1a749378c16225a49ac4ff15d924be08d82da8d43046408d86a08c9b001c326492186f63092335c0070cd5247e082814885730ae413d491d88b614ae29582da9237038c5b6491981b22e2a48bc1d11759244e0de8b2a80ef038c03b4121808a0482488c53713e924360718c82921701fc637490986f2316215ac0e90569241e06f8b5a8b8709fc2e148ff81c62c32150c087054123f60208a2891f713f462d42e780760b9a47cc0dd170523de01f8bba8b2f039c2cb45b781ca16da306c0370c19142e1fb850a85e7073417948ed839a03221cbc0ed072d1a6e01f88fa8d2304245d8426f81de09ba327c54f0a7d0c5618a8c2c8923073424843d987b21862323c01d003e095406883c68c7b064c24b8533064d186630c869a853b107414e80d28c4313642794619978a1a521ecc6190c360214310854100fe2f241ec868b083e133231cc41f098d123e0408085087e111424786848a1b064c28646258cf213c433d46218c421a5430d86908c432fcc31284f50c41189e16682f68c4b))) (q (q (ReplayFast.packedGroup 6 0x12ec4eb41c194de29b450c8a5714ce24a453b89bb051e13940e088fe8777295c520833f13bd0dfe08281b0866b1f0c21087ba8033006402d83130c9d006600c82998936016a00cc05b17ea0a6400c805b0a9e122419a875d0e9e14e4195854b069f1274265433580b60d3c21f848b08820cd426984c28033016c5fa80190533153c5f0844315b62dac09484ef07c6131c2548ab08033016c2a7848900320dfc14c84d9097e082c613429980b6153c14c83ba86ff016c21f837e897f20d444b84bf0ff113be23a8b9f08e11176122845c899b097c262401980b62fd427b854f00322dac1f184cc89b31f9c3d68745097e1e7222ec3b709e510c605e80bb06750ef61e8891a86030c04170432d889a0db41b740198032016c16682c7069e0cb41de843106fd0ef6327854f0e8a1f9c3ce84bf06261eb2196c05b059a193c1a782c70626134c2a7843f08ba0ef4220832d098731741bd89a90e8d0ef61de848b98be1d9222ec335077731741bd83ba887f153c21f8c3904161dfc3ab8b090e9110fe3e687a30f2e12fc3a04431940e110421f43bd841624841058bed0fe90eee3dd8795097e1e8219acc5f0e7d006600c8334869f12945e8433580b613dc5fa433387d6150426641af8a722fea00cc1af150a016c5fa854f077a04bc18a83bb099613340c784a908620f9c0da8147003a006419a8333069e0c821dec05b0c9e0c1c1de443f88b20dec5b043bd88ba016c2a7864f17ea132c26683bd07ce2bf40da81110d22122c21f845a88bb016c2a7864f08ba2324425877d097e0c1c40544bf99122a9c256c49d0c71117602d864f060e117224dc3070c9d117602d854f09961274266841f08ba126c4268c891019126e55387e912a229f2245c47506ce2e9a244c05b061e193a22eca7f0efd0ef60c789ea8777016c2a78bf503620f9c26642a989f60aa21dcc4d909dd0dfe3e5880b134e1df2196c2bd16d90a66105829886170e1423343038be616a2180c215043600ca160cb2908510aa661c851904b22e1214ccc2508ae0b7a131c37d06f621d2127c37d06f621b202dcad500b506ce15f80cb05b5016e02d81b310b2237c3c48a9f11c106ce02d81b30f1a093c3ed820b04c60c0c4fd426380b606cc42e878d049e1f6c472820b17da207428d8aa2849f04bc0d9805b11ca093c40e830104ce0ca4524424f90ba0cac52441b395aa016c0d9824f13a61de20d9c1b300b6098c0d9805b153e26c43d34267859a27c4313426393621f72127cc5f0ecd06ce5108c38835f00b44f3413d813e06d202dcad500b504be2a882c706162bbc170405b893606bc02d812f027a06cc51c878f152a23aa0d9c49f11561604454413d8f022354450851d11ad04be431883d1472214202dc1af00b604bc09e81b3049e28e424f8c8910520b341548299060e2ba43138b630e21093e457877513621f0a0d9c1af00b604f44208a3910d104f624d805b04c504be02d81af025e06cc127813d093e099c1608a390e210b060f0849f14722c2c25f847b10f9099e37981e1097e11ec23f886a849f126c02d88db0936016c127426583c231520d9c12f00b606bc0d9813d108221345c58b4e8367126c0d7883b10aa04f4421837d1442309202dc1af0936016c0d98265093e151c1338773084a13040f086ab19122b6c3a782c10ef9099e133820b1546091451782a9893e0c841938329030e152c291848a84cf0aac28f87c084cb126c0d7805b036609943b88a930f0909961558a9f0a3e228a0d9c2650366127c2a3883f0f5a2cfc10584c1097a099c36a8adb189a212a133c17105bd099642a8b830f49016e0d7849b025e016c09e852104ca099c3b986ab084a0784560426789fa23ec62383b90ec1099624f82c70a8e322401081e10de21bec363844106fa0c04595845c80b704bc09e805b105d06ce3aa8a370eb9016e54d81b3107e1b541be847b00b506ce27e88fb188e0ee441541af89360f3c0d781b310ca235c34a869311d6127c24483bb19122094132870d15b61c3c59688c284cb078456e84bf09820d14196832f08fe25120d9c1af0936099c56d826506fe0aa43c781b30ef50aa624f8a9f1182322449e82a910450dfe3c08a9f11a9099e24d81af04ca2b4c354426590a2127c6468860836713f424f8c03136d06be1e7849b0366098c0d7826715b6130c13287e70f2623241058bed10520b06154893c84cb2b6c24f852904ca322449e87510553061c387426589a6127c0cc8489136e02141de84eb127a32240c3870f0f3e195410584ad184a098413282c305820dfc1548b37012514a63e689b10efd130e3d7886913621d7a133c1af093606cc131849f04ce130c38881e1097e11fc44b44c3893606cc13181af04ce127c261852916361ab2294c45509a6127c24489b709d624f4644818715220af416684ad0f3d130e24f84c30d5a078425f847f0edd130e24f83cf091202141dd858109862dac1b88c2504161f92261c6fd0d022b740f0832d065e12fc260834508fe0aa459c42678dae1ebc434875f041630941b88b6b187a21320d7c13d025e126c0d98263093e06bc4348711163623220d7c13d025e0b1c24d81b304c6127c1338c890b02231c49e8187159e06bc5648111060231043644267827a126c0d98263093e2134163830f15be29e417042638f0e236c12789b10fa9) (ReplayFast.packedGroup 6 0x154570439b81b223fa15ac3170c9d0a3e12d886883af0a3c0eb8968851f07b401285af0ac601044dd8929002a08fc52041d783da00942dc85e309ca0e6c53085b30b960a3c102822103ae29b41f087db1482090c074851513ca14e20ebc1ed004a16e42f184e50736298402987e70b66172c2f9828f080e0d6c59d86071252290407580e9056a24f457a81d713bd1f9e27286968fc7014c1af83e107191f6e2728c7b0b5e158c303800913761f6a303c4e518f616e42f186070fb708fc49447b98816274a06dc0db11dd1eb60e58c14868f0d1c2a1479d89262b1a1d2c16b1225044e08983a507560e9c1d189308227044c3ce83b1075a24e23ceca8d076624b2089c113151d140615385010a3118e61518c2e82f305e429f45b188b2149c26e455d9552016a107c55d0fb61ee43f38427041d157632783130f5a0c1c3ce855d093a25f4188455d8a9e18e4107c7e314521f9a089c93b153900560f6806104be010403f85b1002a15c42ae855716a2044c107443f887e295a14fc475020613ba0b4c9cd131e05a448a422d853e08b2548c1cb06752a16268897e82f3110c5f0846300ae0e341b1835d08e211d40e8817918c5176602183810bb2024a131c26310fe0de444e460987f2182253fc1b903c929f60b887f494f305c45b9477d82de1df2290c4030a411ece3d8837d0f6502b624085f50bf2176c2d28399016602b40f248f9880a12dc1cc88f90901128e20084b7094529d61d88763163e25222c4c0fb0b1129264dd83f9192529161158ae89323041c4c845138a262dc41904a39861e052a51bc105032d28ce02780a4945f109428b4a21870e119a13dc4f504f5281e017801f02811c6e503811702321c6a503c731022a1f322a9c40b07be0f221a6c553069924ee1d283af127527ee27a843685cb0dc41db8710843b087409f82e493eb13d402d49f18a820fac1f880ef014526de07289b68053068401449eb852e0aea4f3c0e7174914861ab8c18813f021c04f852084030f841004073807a0ebc03949e584ae0ac24e9c3db086d26ee1d48072936f0a142bf439b87f20e841cd49b186ba31d24d5c5df0ee525060de8940935310a41e78ab9129f1214251494981be05d4038424b8516092a4a3c3a1171d0f061ab83c0928b14544a2494187f62aea49fc1bb050615ea2fecb3d181901ce0718072873b101c1ce425984b217f249ec0e907fa14542168b1705612486136848a874b0e9449983a9152d0e961d083a5127d067e0cf894082a706e40a9442b87a210ac27585ed0bce0f0224cc057029110ae1e8842a864f038c1d9842f166601c2062c32703960c82060c4b10182034a00ec01d00620e3a060c0c501820234044849884e70814139491d83be0d12486c08b01122e5247fc19d03c923f62f1858491f7022c0448be6832b06541298a86832b00cc0ca8a74858709e407680a482270b0c08982da8d3b1abc35f811b0d3923e62ed85f491ef0f7c077840b086d130626085450a2d237e1058bfc918b15c434d48b3957a1dca457c3e5177d22ae06e877307a62ef2356c0e30d5905f60be824102fd116e022845a887b0c7c248843c856f0c4c15b474585461d12454c253064d172600e8b788a8f151c019451b839a146a0f3c4b903cd038602e80e104fe02d2014c33f05061722011c0310052008c00e8a869147110c43ec15908e921de07c81b9148914e6024853889ab01445f8437588862f6a108cbe100ae118a0cfc87d033e21da00ac25f002a00242d885710aba1c3c10884d506ea137244bc105020e125a43ec1a110ed16160dd80e70b0921de4a7819b128d067e0cf89aa90eb00ec03845cd8b4e1732434c0370121218e07f818a90bb10542498c70909712140cb484385062c0a41fc5a703d120f62fc8480905f00dc038481d80362072411c59b0b452076017838c8bb317642bc47f581ce2df216ac9e505a91f4e02581468f970e9c5c847c386be2a623e0c54104e9173e2c985ce8f4f05640c1479380b22d3410f442b87ee10aa1e2c41507891e3e251818b0b3618021a5c34b17f51e36224846286970ca41a547898652314a3c2c44f08e91d16269874509bd10e61ef84388efb00e407d819b01be062c2948070838f071c2e7477b880a31f23bac3f918f91dce1ff835b07311da607d81b703151d961d883d517451d8e25b81bd120d1d8608488ec8ebb029400f83c68b1300e42c4445b86aa0e8c22b83808203040407c845a8eab046c22f474f8a620bea3a2cb85040a091413a434b85460d2a3a0c3f912190ad614282b48c0b058c302471181422eca150c1d305411c3e06d88fc8df7153c26546f181b223da36ac54f0ed10ace2e582b28d8f059c5a043518aa60d42356c3af007a01c2304c169121a0ea42ca8609002600145a246ab81022c02354c05707151a4e08b845a8d2330245d383ea8cab056c30bc475097e11ca2a5c15b05f5151e16889488a7303ac05345298b361592291c057028d1486019819114e90dbe226836e8a3f0b34574451d894a2f3a263c08d098d146e0e9832289332d4c24c44fb808623e2279c2c705c513660e4810902bd131e1af8032849713ac12544c38356061225fc419073d0bbe29c82ee895303e40dc855a824f049c01942cb85920b2c01942d1859e0b42245c05316bd0b4616880328913103c21a443f94aa)) (q (ReplayFast.packedGroup 6 0x1bbc37c83770dc10cb6374832c86cf03cc21b430f805e195209cc44702710c360628b6e85ff039c4a042e186ae10aa165c4fd12590abe47e8398843b226c53a421b898e1f9a10bc15902fd0856141833f055d052e0f68015004904fe028830c82570874170821705950316187864f018a0b1c51c805a8247108c4f340c585fe23ec1638ac909e6052c10a821b018a11440918547159e136c1b3813f05fe0b1c56488fb042a04ac27940c585fe13cc163814b1592085406244df884e108c39644cf80662644081847287e31bb436c4219807626ea09fc87d10d504ae095813f00662cf410c436386c6136a110c22109a213a21e1c35514d90bfe17f83c2818b27b451b80cd04aa03121e1c30f02450cb636d86770dc1086609f878c832f26541f841238c9e0b1c091814b00b504de0688992826725444b64123858e23ec10c812306ce0f0c47d8219024600bc163812f02662ebc28d8196826723ec10c8133024604dc33a812f06590f0e09b88fb0432048c0178675058e04bc1e18a41019a065a196c8fb09e600c44c882c706da2cf423889f1148202f42a180a3157e13da09bc64f043204bc56488fb02460b1c11d8367086604dc1c48ac9040a0b1c08984df099e0cb226fc4e109be1b46446889113de1fda161c2c304e904ce10d8132843323ec10c8a8f058e1b42547c12f058e2b242798a41042a04ac06681970bfa1a62270c833105618f42704a8d819a02ec15d4197832e2bf210cc21915912a1e1b3847489ef0db41f684f694eb22dc1bb88a691370de41bd889a85d7265c52a82eb142d25864b0847294db00f42c44a4987a221b24b0c0cf16d11c26017838e8de705fc63b46d98dce1b6421286de8ddb1bcc38484230dd924de524891485c7258449b42cb85960b8a379c421084e1bca0b6ca1902da263a524ca130752285a510c057071d0e1e06c8b0284bb27e44a9825d14110b8e1c382e293d30dec2d8463d86f218f2061c0b701860aea38dc68f178e18da37ec1d912f90a7664b84c718d101a614e80688d471a8c38d86fc93cf109c45349e5954a090a4bec72303c21cea3b2c0d70ec90b2629982c882470b1c091461f9892187a217c0e9085d0a3e06b828e8cd7039c33541e781ce079a304c0df0c11251625584c8856f154415b491381022512185c447061510f618e843c88570fdc215478f850a244a3b2c0430ec9070e0e1878e8b130ea452444a3837a128a0b9c1730b1124fe072893e8f9706f44f3466b87f21f2a0f3c1bd03cd06564f4819488bb27a44be42b98cd61174388409b89ea026c15c49cb818a272a374c37b06f21ba206dc07f01b50b26164838714420b2a1a5c4fd06961462368c9e515910c361368c0082470c3409184f28d871b0c19586d08a53121c294451b82ae146c23b41cf83a6073c23b4a41858e2b245208a91159d29061638ac917960c824f5c0550065195622786548fcf114424a4449842200ca19cc04b08cd0cde19b833901a50e1e09f89ea870b0e1c2328463070a1f9a1c3c44708921f9c1c384689403074c069454b85a2152c0a049eb825600ca3b7c9a70edd279610d8acf09e621ae08281428ca7194c43549d383b2315243bc16310ed268e088837117d118e627e865a86a330c41a8429d8c72325a003c007053924f6003893c88a3001c2284547800e151a2e6c0070b9916e600385b88fcf001c3f347ad800e1eb24c8c0071321027e003809e8bfb001c2fe4195800e0652060c00701811e36003878c92fb001c54344c7800e131a165c00705950b4600382d085a7001c1694293800e0a4a4b4c00718290d460038350923b001c5c94745800e2d22069c00701a500ce00380328893001c224467786fa1b6233ac2c7061a052a339caa9003119c6155891c8cd713d405082788cb71d1428c4653963221e2180c3150dc1048e09183008c9b0f444374301800e0c0231ec37d1059187e003863d17b2094c2284139870a118a093c0070272049a003c007062630b400342fd94ce28642728a7684f70fe41cc4065890a062a003c065000e0c3c183865304f6323c335427b8c9a09ec5ad861e84f70c5c0324069814209ea033c1bd03c9019632d867500ce01a400382fd06520194338867317fa081457382428ceb268c32d80070cee263427e86749297015c5864535863e14d2496c92d0a2d251e2aa859f8b3e2c4a4a2c07f010a252a159c3fd056524f623a8c170a66151e59a854688a7018c2038b0e88a3114c2288032885f0ff428a842e905f153c41745298bc614a447f493b82da2bfa49cc417078d0a76045829c926302ec067843a925b0f4427646a38e361a8c08d86ba92270ff44a248ff8072037c0b7806e91df020c13f857e915f03d421d41d794ee28045378a6703ae2862451c76916861dca1e6c0a109ea0f321bac44308c6228c349837484e7023c139469386ba12fa2e6c44317c2228c3f3835d08c514ae017801f02910abe07282af0b9a07a2146c1150a561a4a144c28d05122822434c7090dae077c351482f894a132a3f3c125026a00ca1cdc1b707351df60db877c8fb700f453a415382d6054a070c08301c11da61ff8c948d8f0fe44a3460781ea27aa21cc0d7105d071e205843882cf059c0e345e383361da21d0c0ef115d0ace07282b2850f0e8414345cb81f21b1a1b5c36506d501de0ba80768b73) (q (ReplayFast.packedGroup 6 0x17bc2ef877483e726bc05ec85d142901ce06a80bb0d36024c3b487bc801f176c3634003812a285c50d8003096a2862001ca1b0006284c0078953139a01fc0318095142e0fec3f380d5017e01cc3e585eb08520f3c1e983d7142a290c508407380e6025450b83fb0fce07cc48a80f114160a0c13f8a0f1412087c2f785ed0bbe15c405e8773142902f604a8a1701aa02f4111870f13f22f2c12b831d10d2025a111c3cf07ae24e41af8a10843f1f9c04a8a1701aa10a41e98611142907ce0de8095142e0fec3f380d5017e07cc2f7860308520f3c1e983d7142a28444a78c7083e700dc3f38567106d01ce50e8073141603c44e680630fce025450b81f30a06165c2f785090fce177c1ce41f3922a00dc4e6807f012a285c3f387cb0ac620da039c07f00c6025450b87e7050a145417f89cc801f000c5098a1b001e28540758915012a285c50d87e703e601cc50841f387f600f41de4073942a0d6c4e681bd01da282c0318095142e0fec3f380d500e6282411188ee80e7014c50a80eb012a285c03981f3043309ac10f41f3922a08644fc407386b6025450b83fb0fce324a007c0ed1416025450b83fb0fce035400785630ada176c2f98073085210bc1a983cf12722872007c9cd037a03b45058063012a285c1fd87e701aa003c2178a1d0c22282447781f30bbe01ca0f9c9cd01d624543f38009106d01ce3f38095142e0fec1cc400f939a018c04a8a1707f61f9c2f785eb0bbe01cc00787ca80e703b450580bf050a144c50e4003812a285c50d80030cda28541b281f312a603ac076891514160a143fd8a1d0bde24e42b383e100e507ce0f985730af2159c2f987fb141603c440e891483e7286c001866d142a0d9405b886b122a03c450589cd050a09fc50e8a0912720f3c566870f0d3627e44c2889703e627aa435c66d142a02c404a8a1707f61f9c06a881d0ac615b42ff85f3135121a60ce89ae903b273401b87e7106d19b604a8a1707f61f9c33685ef0bda159c2f3881d141603b40788953139a245401b88379292286240ec095142e0a0c13f8a0f141220743c88a10903b142c24387648f2302fc558407380e62842336c7e7012a285c06a842907a60f444a98a1101da282c14287908007286c336895301d603b450587fb122a273404a8a170fce0354063805d0bde17ac2b387cb000601c23fdc7e7012a285c21780ee8cdb19b44e6479193622872336ca1b037a01fc04a8a1707f61f9c06a866d0af617442f5848508520f3c1e987908cdb1f9c04a84c90cd91f9e04a8a17017e28641d683a714222ac450947bd930a1eee0648a148f232ae450a478d83422c143024765863a26ba2fec21f141115ae1d883ab142213564d88a12819306640ce89af020a032204ac09501df143c50e40c782ea286204aca19018e284407a8a0b050a03cc48a805d01de254c01b807f139a03541d889490ac6025450d8409037a15ea04ac0f501e603bc4a989cd018e284448a8037076225242b3817500ba282c05f8095135e06740db8765121628542038bf7142502562b285710ac6031c50880f514160a14079891500ba03bc4a9803700fe273406a84d5127e15ec50781b9131e02541ea8a150ec20664147856a812b025412d856b863a282226ac4070806284c6048a14818f03d4505828501e6245402e80ef12a600dc03f89cd01aa2acc509840714320eac4a485630aca15ac2ed893f0af615c42af8a0f037a06dc0dc8a1b135e263c26a89f916a2097c06344d5821203cc05b878d122e0bd426a85fc8f1b042405b846d07320d4c2dc46f7939a24540b4816f16d2261234fc6f703be1a7a172c4d305c9076e0ed88688edf0ecc48d473b85a20bda2e4c245065226fa130c3db15561ee42e48389103a31b45f5424781be2dd2103c0c5041d02d62ba8401010a036437880b503c6081c1238aa104c11cb62078a00845328a435d41fb845207ec4e544e581062e62117c23f1256139411789148dcf03ec24381c286c71cb43738363025e1eec572873b0ff50d8e3c6888b0e5a1b9c41b81e106c60d0a396c72d0ff60c5441b8c3b0f223222396c363061214fc44a879115c50d8e44883630ff60cac41b812f0f761dbc1b187fb06561cb21b1c329060e0b3431387bd0dce2b9441b864f1116078419081f906c621fc23d89de86c7278c1b18b6a8f7b0b341848bde8f2312742a7888b093e220c2258471181212523c6c64f060e1e3418b86e68f1b1fec06287bb0e772d6c62280cb10fd1cb619482b7106d1c9e3ca820b0e8d1c26031808507fe15fa112c28104491c1e0818b3d0b710fce2a083f286ff0dfc0da46fd88ea11dc2258aca83b725f40ed86fd10bd087e0f980c5043d0ae662e8c3906e2081415c46ef84162e7226ac46d03e909c626a8271156d183e1fb83d10c1d1bb601e80710d5a037c4e846e980361c221bfc37f0fa5152e503854a8db3284c2028a1a867301ec0bd83388cef105425844df8e4e137c39d44e183ea1382091c123084a21ba33ac49f1101195626383ee89db13f462542e598ba0b942764197832e10ca2a3c9550e0d0c2e503830a8a3704ec4a5846689ef0dec3de44f3884e28a2270c1ff0585136e62e84e318b2083c105879088a3015410f42cf859e2912011c253004506c6026838e827b02845f181b1020a148a096c12d0279111e2f28b648857) (ReplayFast.packedGroup 6 0x21450a40c9943201ac50b800101920eb41d98a11122a11840bb8338819328640358a1702d2284c2378a1b096a00ec36f8177122a28640358a17076605a45098455007611bc50d84b50902175406489cc82d328640358a1702d2110c1ca847482d3051c50c806b142e0e9c22a803b0dbe12040bb85d50e8224520a3c4bb139903c62cf83ec80d710cc0358a1315662daa035cb6b143200ec1f283db12a6285403580ed017705dc556406b87b628541ff83e500d6254c4e6806314320f3c22a8001131e03c408583ab0175042e4e6898f0372036401d8183047608fc4fc8a0b00821c3c12f85730ade2c542c9893f04fe2d9c5078765141103c61ad803b11f21dcc4518a1b0bc2121420784b10b2a0734077cb67135d03b648a80d587560d6c1ff8c93087100ee01d89cc818f0f4c45940bb82f6245205bc915012f0ecc50c40958d8e284a007c00f0ba501de1eb85d8807700ec4c28171143100ee063891502c20004025807a800703140a34001816e02ec00189cd0002254c075891500ee066401d816102de1bdc4c282c5009e152a01dc00112a603ac48a80ed141600ec50d89cd012a285c3f380d501de025c50440ef80ba06f41fd88ef0ace2cc204bc00112a603ac48a805d01da282c01d8a1b139a06f404a8a1709720fec00185310a66035429a8319135e283c040833f108501de000895301da282c07589150076286c4e681bd012a285c1fd87e701aa01dc2d285a70ace0384504809710ea01c44fc80350431025e001800112a603ac05d8161059a1bda03bc00112a601dc0768a0b01d600ec50d89cd037a025450b84b90006035405d81e703ca0cfc0b08a0f05ea1bda000c03b1436273404a8a1709720fec3f380d500fe042c21485ed0bd617c42b885a701de079c0498001008200dc3e589f9122a08d450582a5012d03be0788985139a03bc05d8199033a088a085c095142e0f5c0858a1081e3025450b803b1436273425c83fb0fce035401f81a101e2284408582c10125042e0778095142e02fc1e783d318e22852077c03b000614cc24b8003063603bc50740f187ae0b0427d40ef8076286c2a280ee80ef025450b803b1436273425c80eb01aa263c0b48a7f0b4a159c03b40bd81fe263a039ca15010a24fa01dc003012a285c01d8a11021601cc48a86ad0ac615a42b685db0b1e169c2f986c7142611bc50c898f017a2d9c50789af038a04344e684bb120e183c0cc88ed142901ce085803b1422000c3f38095142e035407880eb00e6282c4a989cd142601fc1eb846f1432263c25d805f03721e343c78985143a012c0b585730aea164c2fc85a716ce120453f89af08aa0664163891e82d7025450b84fb175606640ce825704b626bc21e8a088217042c4e68073142611bc50c816b131d01ce01d8a1101d6254c0218095142e0f5c36385dd0bce15c4039410b8076284404a8a17122a042c1e18a12821711bc0b6403b812a285c01d83fd07f2135450e4077922a1f9c598403b943200ec085891500ee05d44e6410b800614cc05b804d021611d41ae82d2821727340758953009a000c29987e7012a285c05b82f5021611bc2778a1302ee26140d0803f115628541af82d280ef00ec00187e7012a285c48a89cd09760abc4c782f5021611bc48b8a1300ae1d042d385d50902115417f81b700ed0bfe3fa819905a303140a442af939a1f9c05e8595019315a459840bd80062d9c03bc31b135d00ee4e68a0f00ee2454078804d0692286403b891501e2282c19f8283037600ec4a9807f00061f9c04a8a17017602dc25d80bd02c205c40b58985131e11bc5b48a1305a2018c1a982ae817b01fc32c838680ef06ec01d895300fe000c3f38095142e035402e8037143212ec0ba89490ac615a42bd85a705120e6c18f89ae8077025450b80eb01da245450589cd067e06ec03b8a1880071f9c04a8a1701aa000c50c80c9122a02f44a980ed1416273425d817505fe2844235803b088e25245078569067e06ec41f446b87fa0fe41fb8a1d1426285423583e118c9111e05e89531432032448a89cd02ea025450b84bb01da282c001803b064e14545628a1c80770bfc50889cd019224540018095142e02dc0028039007626144fc8447142618244c7846d0e0d111e4e680c9122a286400187e701aa11bc4c781b912750bfe50c80c9122a02f44a989cd02ea025450b84bb01da282c3f386ed0ada17cc3fd40bd817a273210fc3f7142902f60648915006e286400187e7012a285c25d894902ea15942b4856d0ae2169c2f9839b135e087c50882ff079e0f4c05e42ff8fce025450b80d501761a6c0498429130a0fdc3dd421f8192245450c80370fce25242b685f30aca15c404a8a170976000c05d83d709f6183c34d87bc8193286400187e7012a285c06a80bb01d6254c4e684bb05fe28441eb821f033206840ce8985135e032451b8a15090a0fdc223850a843f03ac4a98095142e0bfc50883d7043e284c50c89cd0976000c3f380d509f615d42bc85a70be610a405987f502d60ef6237898e85ff087c3c88a12843f03ac4a98a190006025450b821f14220bfc1e783d30f86285217fc095142e0fe44e68a1900061f9c33585ef0bda177c2f3857116ee01ce0758953139a1a6c4c280d50176024c0398199033a1214111ca37135d087e4e680eb12a6025450b83d70cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x132406d84810bea2514252858f146e03ba021c0431566285a021c04312a601ac04a83d3142a104c5584095807628641d984390ada17cc2b485a701ae001400484b308520fec1fb8a1b142a23b405989ae808700141d0804280d70d7402b800500760004016802701ee040c082898f135e06fc0338953146605442cc85f300d6245403d8385071d01ae00283a1142e00045198a19001212cc07183b3006d019e081898f020a26bc0df80f7001212cc01d81510b2616940594047974e285a002ca19001200144a9806b0076019c5088047142e27340d589af036e12cc0cc80e703ca16942d485f30bbe0eb405e8095012e2ae421483d1142902f601d80671422011c50b800512a627340d589af036e0024259819901ce07942d285670d5a24542d1859b090a1a644318003131d025e1fb817080d700ec0338047142e00144a989cd035626bc0db80090966066407381e50b5217cc2d1859b079e2864199866b142606342428acc808f019c508800512a627340d589af036e00240cc84b30076011c48a803d01be07942d2856700e20ec450c4047800a254c0d589af009e06640048001008e103403d8177131e10dc07f84b307be0f9c50a8ab71436121c20081c2808f00144a9804f00120004509804707ce01ec55b817708ed011e0338a1106aa28641d18063000a254c4e681ab135e06dc040804f0332002401d8001014e01ac137826d18522adc4fc8a091436011c0f7877b11f2177422a8557000602f2035c4b30076000450580e503ca16942ef877b1436103c21b4067800a254c4e681ab135e06dc0cc80090002019c1f2814900d6245411f80bb1432282c21b898f01ca103c07f83a5143501ae50984b30076037c0f285a50b4e159c03589f910ea0eac50c406b89160f94490826b04e2282c50486d901c1019e0028953139a06ac4d781b703320024259803b142e039c0f285a50ace010c0338915126e2cc2033ca170086284c1fc800512a627340d589af036e0024259803b0332039c0f285a50bf228641d38131131e000c22a8480808700241ae84bf099100de1e783e1043e10a2002c009033212cc0218a11000a24544e68037142e025c06b803b087201ac2b48a1b0b4e019a01bc0c9135e27340028915008628440048a190112035c0cc84b30076000401b814914260eac21c85650ad215c42d381e50ec606ec50d8a0f081e1eb43a28a09051e282a0a4c40d086d00de01b80d7079e0f8c0498ab70aea286c2d387628193023c4c540b7816e285a002c9cd000a285c0048043142205240008a19033212cc01d80c914260e9c1fc8131131e05dc0bd4131837229fc08385a08193015c064813100f500160218a110176263c0cc803b001212cc0a489cd14fe168c2b885a50b2606e4556813102a2001404983cf0711010e021814981b22732021ca1906e205b44c7804302de052448a416f935e0024259803b076210e42b485a701670e6c4e6404382da263c1b88199139a02cc50983a306aa010c1e783d707aa285c50a8149122a1f6c50d8493165d05265b580028087010c01d81690bb2245422a8002816727340b6898f0086066400484b3007602cc1e780930aea169c0f281bd029102ce4e680890086066400484b3007600040ba80930ade15d42f285a703ca02cc0de81bb1436283c20c8c6b0f5a247450a8c51078105b60048351008606640b785e10aea05b40498a13079e05d61ea8171933228520b7c199001212cc01d85a714fe27320b6c3550746010c259803b0eea0e643b98a170166101c50a8a1d139a246412b86071416096c3088a0882d310e406b8ba0829311bc50d414784fa034a03ac915007601d2083c5db0b1e0e64009815080d7039c01d8037087215942b485710b4e024c60d839b079e07ca001c103009605dc001400980d628640048a110076000455f8a17075a041c48a86ad0ad217540a38482820f14fc50c8009142201ac0008abf142e0eb41b18551139a12ec11f8831110e282c19f893480d728640048a1100d6000450d853f0a82041c48a804b00f605dc4e6847708e612dc557844d18121a4450b8a15043a194c127864c820f286c50c8009142200ec01e83b1139a035625b8c1f129100260b48a131432041c48a8149079e035450b89cd07f20eac33585ef0bbe159c1cc80091291035601d83e507b6254c06a8a14829305a450983ab00d600ec00086a906be285406a877312a617845df81ab0b4e27340cc89af0ec606dc50d87f50912285a083ca19020e05a4509805700d600ec000807b02ee2734062898f08ee06e40a4819902da1aa4244835f142e28541d387f5160e1dca0b6c05700d6041c0628149033206e450c8169142600ec1e7816d142e19ac18187f482db000455f410782d2041c081847482d70b8c1da8a1c82d3015c0358b5c81d3031424c40c980ae2d72035c03b00d6285c50c8169142603244c780db01d205ac0c186de82d701ac50b8147143103a60358a17143205a450980c9131e036c02f89cd01ce12ec0dc866f02d6284407483650272292450a416b80d6285c50c8169142603244c780db139a12ec33781b901ce017c1ae80e9847e31d45058a1d085e0ff4142856081b7017c00083ad0766284448a8461047608fc4d8833913f2282c50e8131139a03a41fe82850a2a12ec0dc80db12a62efc1e783e113ee) (ReplayFast.packedGroup 6 0x285c07389cc80df2454071806e80cb01544a9800108160f7c03281990eb9019602a895300ca286c1ef840b143227341e38067896e000c4c2803b06a60d7c1b28a111426115c1d180ac80cb124c2a940559432000c4c2808f007e273406c81a100ce004c50d8055135e124c5558a1108ae01944c7887709660bca032c1b50ec101564e68003130a06840098a1901f606dc036858b14f2015450885a31556166c03240b7892623b40178ac680cf0edc05e8003130a00fc50c803b000203640de81a1096e2e3400981e5079e019c2d28a110bbe1dec05b8a12817b245406b806e816f104c21b40b1922a01de11f8a0a80df01bc50a40718bb6285420984171426287427f839c80df28640378a17096a24541d9803b0006261401c8c1f00e101be50c89150002102c03784350006261401c803b079e0f7c1ed895314220ec403b816880df12cc50c8003130a245401c803b00de15a42ea80b118262842058c0010f71024e0018985007200ec205840d142a3084509407783422732014c9f904be282c0098003130a00fc01d823f086624541e780d7170d004e0498a0b0052245403b801300b200ec05b860d04ae096c2fe4093846e004a014c23b0027004c4fc8003130a024c07d89af0112285c06e803f0076000411f8a0b04be2d4450c89cd0aee12ec48c80290abe02c40de8a0f0562286c48e80e88027004c48a803b0989004e05e89150006261404980f9131e03ec4d781c9002601dc50b80dd007e023c01d800104ba0a4c03785630aca176c2b88c1b142a031c209827b1425024e03b8a170006261401f808f0076286406d835f01c2024c48a8169087218341e7856504ae2bec08f811d08aa0b5c3c9825d0c8e0e42049c0db1812024a05ac35f029e2ae2049ca1700ee286406d80e10006261401f803b01260f3c05a811f0b1a17ec3e18a1b096a120205ac0db00ee0d7c04983cf009a11541c54093942e01dc06d80dd0006261401f803b012615cc2c5811f08aa02d2070c3a71812284a06dca1900ee285c06e8003130a00fc01d8a1507a6024c2b985790b1617cc08f80db122a03841d3847914262b0c11f89b1141603a628a8a1c81c301dc01d8003130a00fc50b8a19142a0f4c06d8915009a11544558b5d1425036e1d9816880ef285c508807701ab0eb450c4077942e284401d8003130a286427d85730b16037422b8b73002601da064c46f02fd031e0008c090f7224da05ec91513f200ec2668a0a8177000c5f08bee816b2fbc4a9835f1426000c4c2804d07160f3c50c89cd0d362ca433540b3874e286204bc5930c0902564c780178372000c4c280f900be068406c803f010a00ec00086050f1a16442c98595096615c457d85a50d36047c08e83cf07aa1154508804d071612241a98a1b016a005a03ac605131d01ce00188ff130901560018985033603ec01d8a1900aa2dcc48a8067142101b600189850b3a0622033c35f009a07c202ac003130a06dc53e8a1700aa037c3b18173143628442378aab142612141d5877c80ab06dc001898501f6263c02a891501be172c0b9859d1422062c2428aaa80ab000c0bf898f130a03ec01d8aad14222dcc5bf8586809703945a340478ef62c745b940438002022c48e8a1b0006261401d8411139a1eb407281bd135e066c24381e51046178a01ec003130a00ec0008029067e08544a981e904ae080403985a08013000c4c2803b03a207344c789cd135e066c53f40058d5a2ccc3074003800600245b5803d131e000c5088a19000a14b448a83b100d62732004c03d131e000c5088a19000a0024259803b0ad217545b5852d122a0ec4241403d8006284401d804b020a26bc0238043122a00f45c080748087012c02a8043142600040048003000a041403389530a3a28cc56680f080ab012c0178043174e284a023c02f0086284c0018a1114320eb4023404b8006284450c800500aa0ec40254055829a000c0028055135e01b4025c04b122901b64e68003142228640028009096600ec000806d00d6060c2b485a70736254c043804f140a28cc0a1814102720b24095405580aa286c50c80031422001401d89cd0096245401e80d48097012c5b582d080ab053400180050922118c02a818300960b4202ac14502860154564406b807a2522021c003143228441d1816a80072864002803b0086284c0018a170742254c0358a1501da02540218a1300d628541ff80050006285c1d08953001212cc01d80bb131e273406c8131033a2ebc23b84ab044502560218a1300d628541ff80050006285c1d0895300fe018c02b8a19001212cc01d83ab122a02ec556823b047e263c06289cd13f2282c0dc804104be085448c8a0f033a26bc48f81cb146e042c5e984a7079e0d9a035c003142e0d7c1ed8aab088a1aa2001c04314262864002803b00020fe41d3806b012e17bc2f58567012a2854059895308722454001898f139a06e408340b387c228ca04bc043142601ac04b8a19139a19ac1e786a8812f0014062852a812b28641d389aa80d7284c50c83a707f2001400484b3000201ac1af8139142a2efc4a980dd018d01ae22a8a1314320e9c1fc841f001212cc01d84810bea17e42ed85ef0ee6285426484a5082a0f1463983cf12a60374214404380ae28640028009096600ec000806b0086245403d80e902ee11544c78ab3142e)) (q (ReplayFast.packedGroup 6 0x254c23780948013002c50e8055141e06ec50c8a1b001e28540428003130a000401489150072037c4a480370aca15a414182890ae2169c5058007002200240e68953097626bc1348a17033605cc2458a1080530154507806b007e00a41418076807f286c0318a1300be0ef2014ca1b0016287420e8055141e06ec0078a15010a000c4c280010afa160c2bd85710abe16840088953010e012401481990336028c4d78257039a034c14b8b55141500a60dd800f142a02142bd85a10076012c03b40118376000c4c2803b0342004c378804b03c6095c505833d0c0d002e02a8a0f0376286450d800f142a02140018985007613e4148800b142200444a9803f01b206840098029006e2454556817f08de284c031835b08a62f0411785a10096282a01bc05d006d00a600189850022254c06c8055141e0a440dd8a191436003c50a80850052245402e83ab0afe284c2e583bc805300444a98003130a068406c800b1422015450782910376286c0078a15010a00ec000804d00f605fc2378a1300c615f45ba8571096608ec01486f08023002c5088a1914360004008808d122a0144038408d80020ecc1d58a1714260f940a4401180aa283c14881bb1432003c50a808500062614008891500ba00e406f803795e22522008c00b1422015450782911432286c00180010022284c031803700e3285c207848b07ca27ec55b8434806f06ec0078a15010a00ec00080e7097616145ba85f3033200dc5df401188de1bca005c055141e0a440dd8a19001e28540428003130a00ec22b8065122a00440058063142601bc036895280df0f544d64011801e28540428a1900aa283c0dd829100ca2454001898500220e8c509806d12a603641ea88c50af901b650d800318ee11bc0be4011801e28540428a1900aa283c0dd829100ca2454008806b81ca01da008c00f142a02140dd829100ca24541ab8003130a115c022803b0afe15f45e0858b0bae16f42d08381079e0f544a980490aaa14e40cc825700962dcc50580111852092c504406580ba0ec406f8af100d5015650c8a1b001e285400189850002074c02a840f12d228240328a11008a115c1ab806d122a061402e83b101be01ac2b285670b5a0e041ea8953010e247450e84e5036e06e44d7898f02120cdc5cf406d8006261450c80651422115c50d800f142a00ec000806d143a0a8448e895301120f544d680fb135d01b6001898500ca28440228a1b03a6000402a840f12d228240078a15051601b43a28089010e26bc0d6819f12a6184c1ea8b1080db003c50a8a0909d628440008a0b047627e460585c50bd21484033c3cf086d019650d805500ca24540e98001081e25a4504823b047e27e45058067164a2872033c1ef001e28540018985000213ac2e18b5912a5019650d81d3000201542078969141228640078a15010a000c4c2803b01be01941d5856b14262874237828b0952263a032c0df0006261401c8a1b03a6000402a840f12d2282450c89490aca15c4032895303420244147825d046e282a032c5630b76074c000840f12d22824007808709162474396825718a209f412640559432286c0078a150006261401d8001142e004c07384bb12a6021c48e8a1d00aa245401c8005076625241938a110ac615b428a80530b7617cc5058037014e30a409f8257141227e40f7824a80ab08fc00989531436285c073805100aa284c03180490002021c48e8a1d001e28540428a0b13560aca02ac001010e247450e81d3001e285420c80d312d20a545048a0b0a2a0b845588a1080a3286400183a718ee032450940478b6e24fc2e34013800626140d08012801f000c02a895300ce0124007804714220f8405a404780da01544a980670092014450d8065135e286400189850076000405283df07c2285c50883ad096a115c2408003130a03ec01d85f715f601c45b9400f80aa254c03380491432000c4c280011426011c05283cf07be0f8450b800f1421011e0288a1b1432284c001898500ca26bc07d805512a600ec0cc804701762842033c051143601544a983b700de23dc50b405180ce01544a980510142000c4c28a1907c2284422b83df142e0eb42348065135e1c94001898500e3066c4e64051800601544a9806707c211a45088001130a01944d780fb079e0f7c50b805100da028a028c003130a286422b8045075a00ec0248051122a27e435685650b5a2bec22d83830242284c10586a508de0602033c067003e2a62033c067142201544a98001014a01b60cc89cd0006261450c8065135e03ec01d8b730b1601b2033c0550176254a007c00f08b501960338a1b00ca066405b406580aa254c0338a1b139a124c20a8c731422019450b8a1900e20f3c3ce83ad0006261422b804506a60d941c08a130bae17bc335407180aa254c50c8065142e019c50d89cd0976124c20a8c7314220eb4001898508ae00ec1e28c6b06a602b4509406780ca285c02a895314320edc0018985007612d404789cd037a019c07381e50b4a16842d485930be6059c4c781c9011a28441f080e10b2e01c41e3408d81ce12d401d81bd03ca16a42f985a50b16168404683b70006261400083ad14f2165c005800d00e2051c3e5408f80aa254c1db8065142e01bc50c84b507f6000c4c2803b033215541e783e11422115c1d6808f085220f42f7408f80ca) (ReplayFast.packedGroup 6 0x29203aca07028a0e7c25f844312c101ce037814480e31e242a4403980721ce2037c443053d01b634f86cc80b30164186406b8232266a033c0c50f91019637280650aa20c4c37183630a6e0d2a032c0650a6e1b8a032c04b0d960d8c58486bd09fa15245c28329144d012619589cf06860ab4024405f8612085a02ec305059d01562268a8680a30464198404f8ce6012e0258833009e2b943fb404f809620cc2a8804f093a017402a80510e52013c24e850c80bb19d4265888480a3012c419812f00a21ed202ac04b106604bc3da887b062a2d6c370404f809e012c419812f0f6a1ca4028cc430601013e0278885009620cc188832906260d32027c4b3009620cc2a883630aba048c25e804f02f221ea027c47b0601012e368836300960b341908245111e2a04446404b86520d8c49a888c80930afc4c68c8917da2b4420481bd1901011640d832b10b5010e3ee820f007e1f5c26984fd0cb6317427a82cb0f7d00fe3ee820f0fb21f5c1548742807b2bdc28b83d109b900ee10589b48073046c001403780d2268c5f140298d661aec01b86b7084e00a201bc54f18c21abc35c86bb15aa27bc358402984521ae200fc2730349005e35a8bed0d7d004e09c844880230e14185400f89fa0b92005c0c50f3d002608b81150f2d001e63b837e800b013c08281ab0281000e0028845000622da002c8b9018a1f1419e88bd116e21140038805059a0012003cbb1041a08241058c5909a219f433f853b02ca31141ac80fd0ab216fc2808249150222ea002ca351175000e45c88bd000a000c3bc4005818a237c3e24003917213fc29b896f056d00064e6803b0002001c0de8009142e004c07384b912a600145088003079e2efc0cc81e50b4a007c004801312a600145088003079e014c1ae838c800700240028a11000e285c25c849d0006017403189151426132411f89b11416287428a868c8007001c0048a170972039c0078a15080206f40428003130a00ec005857f0afa2dd42de8199033626bc00f8009000a284450b80e7001e28540038401037a0214001898500760d740088c87131d004600080090026254c0028a1100a6028c12b80870212260c0198195063a07ac1248a0880170014508800b131e005c00f89b1143a0a140088a0a803f002450b8a130166003c50a835b0bbe002413d8a16802f00240098953000a28440298087000e285c25c80e7037a12740078a150006261401d80010b4a17bc0f281e9158606640cd82a7014626bc505826904da04244c1821b04061252005c0090026254c0028a11000e285c25c80e7037a00ec0058a0b002e164c2d281e503d206641cb82890681005e00186051309004613e80090026254c0028a1100a60004148828b141e2824614826907d20d1c15d400b800626140038009142e12e4073800f142a1004005842d012e17ba005c003130a03e40038009142e12e407381bd00760a9c0f485a50b260dca002c0090026254c0038a170972003c50a8401037a00ec1e88005122a03541b880e7085217c42d381e50332251a004c00b001e28540048a11000e10040de80850006261450c845700ca245423480290746284c5578a19001228440078a150006261422b8007002e26bc0428401037a002c03289150022007c242898308d200a41d18a13081a066425b803b00020d4411f843714161c440728b750d02197c15586428053001c50c84b70c9e21e200fca19003e17d40018985001e285400380091422100422b84b706ae00ec00084a3090218041d185e714260efc2068066803f003c50a80070bfe128a00bc0fb0336121c53c8a4f0bc5002e004800b122a28440018985007628640c28457076211a436d400b8016263c03b8001050609fc1428a0f141228740458b20801702bc13e800f142a00245088357000626140228007037a021401d80f90c0a2dec0058915002e254c014801f141500a60f5823513f207bc504826904a9007e003800f142a0a0c13f8285141e282450e8043096e2862005c5950ad201ca004c003130a002c4c786050b2a15a400488ff12290026005898f0006261430285930b4a002401d801f015629fc259800f142a005c4a983e50865007e003800b131e000c4c280f9001e285420081bd010a00ec2ad80b901be02c2005c0090016245400f89af0112072450c80df00ba003c50a8007080206f4042803b000212dc0498147048d007e48a8003130a003c50a8529000d002e004800f142a001c2008003130a286425b800b0dce26ba005c08900162acc509400b800e286425b8009001e285420081bd010a00ec0008063047608fc4fc8a0b01ca00f45ba8a0f050a2c8450e4009800626140cc81a10742254a003c00f142a000c4c28a1b1432001c1ff8403142628740058009122a00e44a485630b1e11bc03a40099436003c50a800707fe284c1fb8a1700060024508846f0023000c4c28a1908ae003c50a803b131e05fc07c8c7700de254a005ca19000600042b5891518ea11bc00f817f00f500260648aac800f286450d800b143a00242b58915000e285c009805112a5001e0058a1d143200242b5891500d6015450781bb1436003c50a8085000600040088a11155a05fc0e8846f000e284c504828900c6160c2af823b047e27e430a8a0a8023002c50e8a19001215ac48a8a1b001e28541d18a1300da))) (q (q (ReplayFast.packedGroup 6 0x14456a80c50f321fac407881703be20543388ad7068a1d2c19482a3003e09145408812803f0c8419282bd030e007c16c406580a21c7c062871915aa1c84049873680a30254032805106521cd427e85490a6e1cca032c05115aa0194048807f0eb20254194885515aa13f42a48525125e0014046407f859a01fc028808f0652233c34184fd068628941a081dd03aa0a9c2a6840101090256166807e81232b5406287a50086023e1668ad7065201fe1918983060e0be2032cad5018a019402186710f49019656a8bb510a219c44654051860e2b5442b88d10e6e077c46c88db076a14144f0404b93d2204201fc8a511b22a1445a403d875a0062010c505004100ce47384fd11d1008627f88ea8033012c1b18033004200645da876b0c72224a019c0c50f6e008656a836305c6008412283b900661fe44f788348043008417183630032012c5fe899f0a3100ce16682e30a6e152419482e30a6e0c1c025822105ed0086025803f0c8200f4019804f06c6008427f8519126a1404156808f065e2be403f404f8a6e13440b2898d188a0cac1778343139e03f4284850702c6020201fc04b11be00f601980c50e7e287c1b14033807a154429b831300660d8a01ec7530096031446f87a08043134427f853709ce1014646401986c6031401e805115aa00643d0854109ea013c39f87150ce200840ec803e807b00643d8820f007a012a028c019041e00643ca8ad512c606ba00cc04b00a22b5404a836300a200643b6806516121d1a032c05100321db427e83070ed614dc0484019941a00ec032805109fa13fc43880190e5501961b182d700a2019404b809301321d1c3938c230b922a8a04cc307176a193c3b3409780a22b5404a4065884a019204acbb50ea50196028851709fe2ed43b5405189ea0d8c028806510e622243058a2e80cb134c028836309ea13f4032886d15ee21c42c08911093e228a032c363007b13f4269803c80a3126c1b184f515aa01443f88873161220aa028c051062e188a028c06515aa02540288099012e18f204ccad5012e01ac046409781260d8a028c0510fe5025627a854102f101c60388042812727bc0064083931a3224204832b057e0d041a18bed15a203940de8082811b0234424409192de099a046c08d1059023e29b84ff09a22ff411284e8811b213427f808d00922132046c49b011721343f4882d1092211c045854f09fe312c41c8aa90eae03144d387a2811720b4426800309e6212202cc1f500b211442334049988e000a006c00d0091011e0068046811300344db4085801a1742041c00d1901020600680b880ff00342c1407d801a2bca038ca83066900be3d9837909ed008e23c89e8801b0314011802f001a020403f80cb034d008e011807100fa031431d407d801a008c038807d178e191203ec07100461924038800d0046020403f807d0c3a076408a81a280fb01c401186d50c7e27bc34b407180e201fc0418be507261a52038c0c517ca194201fc03f0daa00a2006cad5001a18ac011862917ca18da017c00d15aa020403f862b0c962f34330402380e201f4011802f010a000c040807f034e04442478464810b2f54342407d8a9e008c03e8081010a1a1c1a7848c805f01c400686330a9e008c0068631010202145e1802f0c5d01c6011800d010202140388bd70c6101c65e3802315aa02040428bd70cc5008e006802300e21864045861b01121a2a045cbc9178e18b203ec0850106188434b407180462b5432e866915aa2f24417866480472b5404280830046199c2788668804713d45fa8023001a1c6a011c00d09ea2fd430d8635178e1a2a006cad50112016c046807100fa023c01186770019008e0c78ba8801b01f45d4807d00e20664054800d00fe020c011831d04ee257c608809112b20bc44a68943074a2572011c023032201c4046807d0116325c14e80570369022e04783db011609dc18f836d0799023e4fa808500fe020c1f7895b1226094418e8b2312d625e455a808e812301fc041830912b101f6038807d0369023e2a2897680fb023c0388913010a01fc041895b04a60c7c03e8091024e0f642a1853d12c9024603f80850106256c59a83690d2e0ed44b88957154a0c1c4b2408f811a0f2420a8092811b2694038c071011e0284048808d0cd219ec1b18421012a0ca41958c7f0cad025604a8099013a02040428083138e26cc4de829b0c3e10540e980c0811b02840464095838e1702046c08501062f240464091810a020c048408f832601c6042808301220284047807117921a22049c36b0795024634584f10d1d023e04280830c4902362788678811303141ec8bf480e302040428bd6806713fc038402d86ba2752013cb6b15b62f840028443053e0d7409480270a3630c4016402795b60014221808909b22f8409d812903562dac23a835d005e00cc2dc8541004d022e07a843309ea065a017caa902f100b601982d31151009e0ff8278800b0b34221800502b2243418482fb15d61732002c307059a2dac59e8c6317c2110c10880c5003604a456a853f004e30c42a081f703fe07f439d827504f21d3c14a800502ba2e5a00dc01b0281009e0198c310281006e0ad802f003600b401387850d26133a043ca3d14a60cfc4ed40758046016a039c07500e5002634e80090e3a0464389407b8896043a03bc0a316ae) (ReplayFast.packedGroup 6 0x243c0028b890a6611c402b8b5300960c7c03b402595aa016417483ff14de0254493823f147e0004140803b13ba0394012899705d61aac19d81cb1371009656a80e507fe07b4140806307ba295402a8047004a145a02ccad514de0254493823f147e000402882250b6a165402c8a5513ba054c4cb851f07b90166140805501ca277202ac5b30e1206ec4ee401594de0254493823f12ce28fc11d89ff046600040f68015004a28b2028ca6f00a2299404a8083124e297c63b817b047e259c119823b0a1e28fc00089ff029629ca028c051018a001402a8007124d0156537803b0122297c55889b10832193c5398a7113ba12dc2a3405195aa277453780c5007600a43278005028a01b44c380690d410106554809c807700143278a6f003f023c04280028013007c0048807060e193c4618003011628ac460401f8012230c56a808d065624d445f4009818a007c001864f060e2b5400f8003011a00243cb832b18ce0ad4014400995aa007c001808d056a2ed402780090d7e20244068be903b2134451481a9050e2442019cad5011a013c40480330ff9007e0628ad5011a077c01d8c55003d00ee56a808d03be12cc01d8040804f2b54013404195aa02341a18329059a0c1c5ef80278d46009a01dcad5011a077c03f401f95aa02340ef880d0f2e00ec1a18749068a0ca4151801f048a12bc405402d949610ca013c0c503b605144c0401b80f62bf2009c0550c2d00460438083077500165f08005002201bc5b5802d0886118c002801100de004c2398b69019e2ac2009c139000a004425f806e80230ad400d8125026a110c56c80c515aa0014013801109ea185c54581570026084c0ff827518221172013c4330036095c092813508862b640b0800518760c5c2a084e116d6131c016838d004e11d41a983b502ee016410282c300a20c7c5528319072e0104051897b12ea025c47a40a3814623c404089728147006404a88f28083010405181c1014a006404a8926814b249404084c5033a27ca051c0a3139227142c489048147028c4e180811201028e00c80a280b300142218b6b06e22b54062802d08e2127401382bd0222138c01082dd0f521e6c195854c80a32794161401b8222031415a8b6b06e2016401382bd0036136c0108517011601444534059814a110c0628c3b00b2150415a8317024a2b640088a8b0c2e004c0bb8aeb048502962218ad9018a2b540928135000a2a340618c11014a004400981ff08b902961518b6b06e203140888027057a006c26d80210a31006e26d82db0fc100160628be116d60dd400d80050531028e04a89028133026453540a180962ea204ec32d0855026653884871371019621881370875003e007806480330e9c00c40978752006204ac3ab0031024e1d7801881230ec400c408f88fa0062045c4270031020e1d1801881030ecc00c406988f2006202bc4850961003e225800e8037015c00d402b83f201a2008c02b002101261b0804880d308ac0fd40398072010a019c909003100c62108018802300c40084021804200ca032c495001d008e011801880b70ddc00c404b8326003a024c461144100fe0898018804f2cf44ea400f95aa003c42b801915aa003c42880270096108c213883b109e153c339402795aa003c42b8ad5001e28a4429400f818a003c3e780c5001e1f5401384ff0fa1009e00787d10a6e088400780270f321f5418389350652189a013c0c500ca003e007804f004d003e007803f0daa012446880270096006456d802311690126007803f004e020402d82ab1762081436a8019009201a426e852711622704466406980960dc41bc837b113201a43bb404989fe31641bd804881032b6c025405b801e00fc18483410652017c08882db057a2f7a01fc817102600fc40784ff188e006201fc6fb093a205c6468812804f023c04988d6801f009c5da800f007e0994047403f807e023c0d9803f0106016c45a88b113de200a02dc03f011e2d6c007403f807e009c4d3849b004e205c50f8812807f009c1058bfd1199009e01f808b11a2003c01f805b0096009c040808f0116000c08c806b05be0df41028037113d023e04188108117016c02580270116135c45a408b8eb6003a042c47f0031016e01f805b009500fe01f87810a9e1e0c3c3801909fe012c62586730ee100fe24d854f155200640428019007e0cac40b87ff09da205201fc54f02f200fc49a800d1025021604288d5114213b446b400f8e02003c5da86a6801f1c0c025825701161bac382800f0e01022e353804b079e1c0c01386eb0dea26743804081857e0cac04582650dea0bbc56883410686322414084a1096e0404040408b80062d6c37f40858a9e2aa2041c2cd11aa28d4469405188460062025c051056a012c38280c515aa012c01486cf010a024c360407386f60062025c01900a22b5402587210e66193c183873713de1c7a025c04b17c201442a780c502c23184039404b810604540628161028a022c23e8989060e0b6c15f804a8117020c028854f18c2310c4014083818a02140418798810b126c028408395aa03143d289d30e3101f6072807c809f013c041407f8686006421384c080a3014403f88d115aa213c0628093008501963ea89ef0fa10146032807f00a22b54062808513421e92042cad5057e2684622892f02222f84045407f80ca)) (q (ReplayFast.packedGroup 6 0x24006800b003e1b22008c00500120234008880d02662632008c005011a00040048003001f27bc403400b801e0014005800d0052023c3e387cd18b200f4514400f800a002c033800d011e00a2005c0090042002c3cd87e113de1f7a005c0090022003c3f2800b003a2bb2008c005003601cc01786730029003e0028011001e006400080210036008c1c486730b620052011ca471266288c50182ab050207b417385ab0b5e316411340218042010c2a7807900f628a42568c8c8043001403b808d00e60014046800d005211ec2d88076803f1c34027807e8017002c1958078803b002400e850509fe20a200ec01d0a0a081a00ec50709fe1424011802106560074030801e8043009401084ff00e600ac04780268057117c08c8027801a01fa012c0050119008e4d38021804213fc042402186560d04283802100c20bbc15f8c4506560d0c0dc8b270b9e0222010c2bf15a1007e1778343068206e403e401d857e0cac29b82ec80030904000401b8a7a000200cc23d0001004611c8000801f08c4000400d862e0002004c3070001001e554874c800713445148c59083e0dc44888395007d0006327800500120004008808c80030034004864f000a0314000800f0866001c021800311ba2ed403984e30f16266c10280370071001e00680050002001c0998516800f0024003864f18c2000400784330a822a2c03489df03be0784011870b0e7a1e9c02e8018801b0024002864f11c6018c00688c6803305640968aaf127900260008a290012193c0028001001e10cc0628019001a23840398c5d11c9006601d87cd1186237c268877f05722322006c00718c215043278001001e031403489df03c2006c00c8a61001a01cc0ac870c80370c3c002843315660f940068159013a148c0da4009800e193c0028001001e10cc062808d1452011c042807900d201cc46f89df14c20144559800d02b204f404e40078002001c00480050c9e02345148011812a008c03640098002003c004864f00c90026000800f018a001432789310012098455986e9001a057c0088471157e103c02b8b5301e6061402580a680230014226804903620612004c53f0a820004007864f086624c400c8009017e102c20781970a5e11c41b78533003601d404f40098002003c4578011001100662068c090059003637e8abf08ed00265288a3b067e2762003c0070002003c3278065000a0024006801911c601a446340198002003c3278065000e0024002800d0656275c21980c50032000c3e688c3096e2fb446f8a59040a1dfc04d8abe8033001c004864f0002003c032800d018a01a4021804f11c100361958a5680130014412882700262032003c64f000a011c000800f0866018c04280c50031000600380050c9e0004004800d000600740098082803b0cac0098818801b022c01880070c9e00040048005018a00340488085003301e404688df00d201cc3aa845900a2021c22080a0801b022c0038001000a0cac412802310190026004804501160cac41340018c9e0314003841f003e02c40048001087e238c006881a8003001c327841f0132028c00e8b71015e000411f823b0042073c05581d712d2006425d8a3114d228f44fe895504b100860628007014602bc11d823f16e214fc0028ab1073e00d41b48b350632008401287c109b5007e003801f004e028c5b8802b1562008401aca77007a298a015c00701462dc400e864f05fa00ac00c8a4d11c1009e00f8027015a2ac41da8021151200f453d4027803e193c20f80ad0836106416a8a5b11c1007e0138031000a193c00f853f0a82001c20f843f014600745b8802b18122ac41f5889d04c601a4530402b85fa12ec0554027800a193c00f8007018a010c023804f103d007e045801300050076015822c8013018c0458094800f31842a0841f000a0c3c05a805f000e0dc400e8389001202bc04b80bf003e014c5ae80b30102299a00fc41f18c2150418780b500be001c002801d0712002405783f5017e025c1e783710c9e03140da83ef004e3024263808b0166299c01a876e8013013463b8654800f02d402f800518c2193c20f80c5012631dc00383f307e202a4038801f051a002205ac30f000a031405a85230fa6024a05ac7a70466147a049c093007a0204491409394c2024c49440b394ba05ec49240978032025c49440b18086022c3f240af815e24a4049809714c22ac453340af807a020400c892315622492056ca530032295a055c9df0032276a054c4df0062022c39740a78a56288200dcad50035019656a8064808b2b54022402b95aa00aa052cad50d85028e56a8136813b2b540ed409995aa10c204acad510b5023656a808c81232b54420408795aa1c8a042cad510c9020e56a885880ff2b5436b407b95aa1eaa03ccad50f5d01de56a87a880df2b54369406d95aa2182031cad510cd016656a87ee80ab2b543f6405195aa1d7a023cad510bd00ee0048730802b002438b401380e63162007ca6f00a200540028c090076249c0488a5f1562033c20c800f0132011c2278155021a004a023c53f0a82212c26183ef071100ee00a800500a201e40238b5d00aa00ec52f405588361442023c0d11562297c1da803b94e60096010807302650056532801514ca29bc04a8927046608ec4ff808314be1f8c535802501a20334075823f009a) (q (ReplayFast.packedGroup 3 0x160028808800f001445f4003800a006c046800100163184006805916b601ba000c0050012002c00d80010006209440684d100e625fc377880115521d42001c0010036002c0018007010a269c55480508007001400580030002004400788c3115a046402d845e801f001400084d1000e02344bf8090800f00744c64003802a000600180010025000e002800100360024006800b002e1be41058c5900821a92000c00b0002000c002808d001200cc007400380221b7400540018002000c005801d003600645068009131a001a00cc005001202345ad80548023004404780150022023c009c009001a004c0528934802b) (ReplayFast.packedGroup 1 0xc5001a00040038003001600240278004801b0024006800b0002003c3858b5b1041003e006800b000201cc007806b0d89003e001804f0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19365 : (runProg 6 (evenMask 217) (s19365,get4 s19365 0) p19365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u60 := (R u124 Z3071 124)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s19365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5461 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z7527 u28 28) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z3752⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5681 u100 100) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z7778 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2264 u43 43),(R Z4577 u120 120)⟩,⟨⟨(R u1 Z402 1),Z6772,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u124 Z1424 124),Z2832,(R Z4877 u114 114)⟩,⟨⟨(R Z596 u108 108),(R (R Z7072 u28 28) u80 80),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1734,Z3386,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5494 u114 114) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z7605,Z917,Z917⟩,Z2041,Z4010⟩,⟨⟨Z293,(R Z5726 u114 114),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z7843 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2409 63),Z4744⟩,⟨⟨Z464,(R Z6835 u108 108),Z464,Z464⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u57 Z2939 57),Z4983⟩,⟨⟨Z663,Z7273,Z663,Z663⟩,Z1819,Z3469,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5605 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z7693 u28 28) u108 108),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u57 Z2089 57),(R Z4205 u100 100)⟩,⟨⟨(R u71 Z324 71),(R (R Z5775 u114 114) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u57 Z1244 57),(R (R (R Z2478 u46 46) u64 64) u176 176),Z4805⟩,⟨⟨Z487,(R Z6891 u28 28),Z487,Z487⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z3201 126),Z5198⟩,⟨⟨(R u7 Z719 7),Z7377,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1894,Z3522,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5638 u114 114) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z7744 u28 28) u108 108),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2171,Z4431⟩,⟨⟨(R u7 Z340 7),(R (R Z5840 u114 114) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1336 u94 94) u122 122),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z546,Z6985,Z546,Z546⟩,(R u65 Z1694 65),Z3328,(R Z5247 u100 100)⟩,⟨⟨Z777,(R (R Z7452 u28 28) u80 80),Z777,Z777⟩,Z1957,Z3647,(R (R Z5405 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5468 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z7568 u28 28),Z873,Z873⟩,(R u7 Z1997 7),Z3823⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5689 u100 100) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z7793 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4639 u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z6785 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u124 Z1430 124),(R u63 Z2843 63),(R Z4886 u120 120)⟩,⟨⟨(R Z620 u29 29),(R (R Z7133 u28 28) u108 108),(R Z620 u29 29),(R Z620 u29 29)⟩,(R (R Z1759 u100 100) u114 114),Z3413,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5503 u117 117) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R Z7614 u108 108),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2052,Z4055⟩,⟨⟨(R u7 Z302 7),(R (R Z5738 u114 114) u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1196,(R u107 Z2432 107),(R Z4778 u114 114)⟩,⟨⟨Z473,(R (R Z6844 u28 28) u108 108),Z473,Z473⟩,Z1553,(R u57 Z2946 57),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z7287 u108 108),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1825,Z3475,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5612 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),Z7713,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u121 Z2119 121),(R Z4243 u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R Z5783 u117 117) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1270 121),(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z4810 u120 120)⟩,⟨⟨Z491,Z6925,Z491,Z491⟩,(R (R Z1653 u80 80) u94 94),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5212⟩,⟨⟨(R u71 Z742 71),(R Z7388 u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1921 u117 117),Z3546,(R Z5377 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5647 u117 117) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z7753 u28 28),Z1105,Z1105⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4459 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1341,(R (R Z2635 u52 52) u179 179),Z4849⟩,⟨⟨Z551,(R (R Z6997 u28 28) u108 108),Z551,Z551⟩,(R u65 Z1701 65),Z3355,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨Z783,(R Z7458 u80 80),Z783,Z783⟩,Z1969,Z3670,Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5482 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z7589 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2013 71),Z3895⟩,⟨⟨Z268,(R (R (R Z5695 u100 100) u114 114) u120 120),Z268,Z268⟩,⟨(R u7 Z1149 7),Z7800,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2334,(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z440,Z6798,Z440,Z440⟩,(R u124 Z1436 124),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z4898 u117 117) u120 120)⟩,⟨⟨(R u93 Z631 93),Z7220,(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1763 u114 114),Z3424,(R (R Z5303 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5591 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z7645 u28 28),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2071,Z4091⟩,⟨⟨(R u7 Z314 7),(R Z5763 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1205 u20 20),(R Z2451 u127 127),Z4786⟩,⟨⟨Z479,Z6858,Z479,Z479⟩,(R u93 Z1580 93),(R u121 Z2962 121),(R Z5018 u120 120)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z7325,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1833,Z3500,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5626 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),(R Z7733 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u121 Z2126 121),(R Z4303 u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z5820 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1277 121),(R u57 Z2509 57),(R Z4832 u114 114)⟩,⟨⟨(R Z515 u43 43),(R Z6939 u80 80),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1658 u80 80) u94 94),(R u126 (R u124 Z3303 124) 126),(R Z5219 u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z7418 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1925,Z3613,(R Z5392 u115 115)⟩⟩,⟨⟨⟨Z163,(R (R Z5658 u100 100) u115 115),Z163,Z163⟩,⟨Z1121,(R Z7760 u28 28),Z1121,Z1121⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u71 Z366 71),Z6724,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1370,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4855 u117 117)⟩,⟨⟨Z559,Z7016,Z559,Z559⟩,Z1712,Z3373,Z5260⟩,⟨⟨(R u1 Z823 1),(R Z7468 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1975 u110 110),Z3692,(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5488 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R (R Z7593 u28 28) u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2021 71),Z3974⟩,⟨⟨Z287,Z5709,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z7812 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4699 u115 115) u120 120)⟩,⟨⟨Z456,Z6811,Z456,Z456⟩,(R u93 Z1484 93),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4944⟩,⟨⟨Z652,(R (R Z7253 u28 28) u108 108),Z652,Z652⟩,(R Z1787 u43 43),Z3430,Z5319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7668,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R Z2080 u120 120),Z4190⟩,⟨⟨(R u71 Z319 71),(R Z5769 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1220 84),Z2463,(R Z4794 u115 115)⟩,⟨⟨Z483,Z6864,Z483,Z483⟩,(R u93 Z1591 93),(R u63 (R u57 Z3031 57) 63),(R Z5037 u115 115)⟩,⟨⟨(R u7 Z710 7),(R Z7357 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1879,Z3506,(R (R Z5359 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5632 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z7738 u28 28),Z1077,Z1077⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4421 u100 100)⟩,⟨⟨(R u7 Z336 7),(R (R Z5829 u115 115) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z2518 57),(R Z4838 u100 100)⟩,⟨⟨(R u107 Z529 107),(R Z6972 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u1 Z1668 1),Z3321,Z5239⟩,⟨⟨Z770,(R (R Z7445 u28 28) u80 80),Z770,Z770⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3641,(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5665 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1127 u94 94),Z7769,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2253,(R Z4539 u117 117)⟩,⟨⟨(R u1 Z389 1),Z6756,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1390 u123 123),Z2825,(R Z4862 u114 114)⟩,⟨⟨Z575,Z7026,Z575,Z575⟩,Z1724,Z3380,Z5270⟩,⟨⟨(R u65 Z849 65),(R Z7491 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1984 7),Z3727,(R (R Z5450 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z7542 u108 108),Z859,Z859⟩,(R u7 Z1993 7),Z3753⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5684 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z7787 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2267 u43 43) u60 60),Z4621⟩,⟨⟨(R u65 Z415 65),Z6774,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u124 Z1427 124),(R u63 Z2834 63),(R Z4879 u117 117)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z7075 u80 80),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,Z1738,Z3388,(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5495 u114 114) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R Z7608 u108 108),Z928,Z928⟩,Z2042,Z4018⟩,⟨⟨Z294,(R Z5728 u117 117),Z294,Z294⟩,Z1182,(R Z2423 u43 43),(R Z4748 u120 120)⟩,⟨⟨Z469,(R Z6840 u28 28),Z469,Z469⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u57 Z2940 57),(R Z4988 u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z7274 u108 108),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1820,Z3470,Z5342⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5609,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z7698,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u121 (R u107 Z2112 107) 121),Z4213⟩,⟨⟨(R u71 Z325 71),(R (R Z5776 u114 114) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u57 Z1245 57),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4807 u114 114)⟩,⟨⟨Z488,Z6905,Z488,Z488⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z5201⟩,⟨⟨(R u7 Z720 7),Z7378,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1902,Z3524,(R Z5370 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5639 u114 114) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7747 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z4439⟩,⟨⟨(R u7 Z341 7),(R (R Z5844 u115 115) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1337 u94 94) u122 122),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨Z547,(R Z6994 u28 28),Z547,Z547⟩,(R u65 Z1695 65),Z3351,(R Z5248 u100 100)⟩,⟨⟨Z779,(R Z7454 u80 80),Z779,Z779⟩,Z1962,Z3651,(R (R Z5408 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5469 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,(R Z7578 u28 28),Z882,Z882⟩,(R u71 Z2007 71),Z3854⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5690 u100 100) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z7797,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4659 u117 117)⟩,⟨⟨(R u65 Z427 65),(R Z6786 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u124 Z1433 124),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨Z621,Z7181,Z621,Z621⟩,(R Z1760 u100 100),Z3415,(R Z5293 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5587 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R Z7623 u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2053,Z4071⟩,⟨⟨(R u7 Z305 7),(R (R Z5739 u114 114) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1197,(R u107 Z2434 107),(R Z4780 u117 117)⟩,⟨⟨Z476,(R Z6847 u28 28),Z476,Z476⟩,(R u63 Z1560 63),(R u57 Z2947 57),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨Z683,(R (R Z7297 u28 28) u80 80),Z683,Z683⟩,Z1827,Z3488,(R Z5347 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5613 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z7714 u108 108),Z1046,Z1046⟩,(R u121 (R u107 Z2121 107) 121),Z4263⟩,⟨⟨(R u71 Z329 71),(R Z5817 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1271 121),(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z4826 u100 100)⟩,⟨⟨Z492,Z6926,Z492,Z492⟩,(R Z1654 u94 94),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5214⟩,⟨⟨(R u71 Z745 71),(R Z7404 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1922 u117 117),Z3547,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5653 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z7754 u28 28),Z1108,Z1108⟩,(R u107 Z2226 107),(R Z4474 u100 100)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1358,Z2735,Z4851⟩,⟨⟨Z553,Z7003,Z553,Z553⟩,(R u65 Z1703 65),Z3357,(R (R Z5253 u100 100) u115 115)⟩,⟨⟨Z811,(R Z7461 u80 80),Z811,Z811⟩,(R Z1971 u110 110),Z3689,Z5435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5483 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z7590 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2016 71),Z3898⟩,⟨⟨Z269,(R (R (R Z5698 u100 100) u115 115) u117 117),Z269,Z269⟩,⟨(R u71 Z1158 71),Z7802,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,(R (R Z4681 u114 114) u120 120)⟩,⟨⟨Z446,(R Z6802 u108 108),Z446,Z446⟩,(R u124 (R u84 Z1438 84) 124),(R (R (R Z2877 u115 115) u117 117) u127 127),Z4937⟩,⟨⟨(R u93 Z635 93),Z7241,(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z1764 u100 100) u114 114),Z3425,(R (R Z5307 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5592 u100 100) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7660,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R Z2077 u100 100) u120 120),Z4095⟩,⟨⟨(R u7 Z315 7),(R Z5764 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1206,Z2454,(R Z4787 u100 100)⟩,⟨⟨Z480,(R Z6859 u108 108),Z480,Z480⟩,(R u93 Z1581 93),(R u121 Z2963 121),(R Z5031 u115 115)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7338,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1836,Z3501,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5627 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R Z7734 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2128 121),(R Z4322 u100 100)⟩,⟨⟨(R u71 Z333 71),(R (R Z5823 u114 114) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u121 (R u93 Z1279 93) 121),(R u57 Z2512 57),(R Z4833 u115 115)⟩,⟨⟨(R Z518 u43 43),(R Z6961 u28 28),(R Z518 u43 43),(R Z518 u43 43)⟩,Z1659,(R u126 Z3306 126),(R Z5235 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z7427 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,Z3632,(R Z5393 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5659 u100 100) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R Z7762 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u71 Z367 71),Z6726,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1373,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4856 u120 120)⟩,⟨⟨Z561,Z7017,Z561,Z561⟩,Z1714,Z3375,(R Z5264 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z7469 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1976 u110 110),Z3696,(R Z5444 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5489 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z7594 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2022 71),Z3982⟩,⟨⟨Z289,Z5710,Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z7819 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨Z459,(R Z6814 u108 108),Z459,Z459⟩,(R u93 Z1485 93),(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z4949 u120 120)⟩,⟨⟨Z653,Z7265,Z653,Z653⟩,Z1788,Z3443,(R Z5321 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5600,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z7689 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R Z2081 u100 100) u120 120),Z4191⟩,⟨⟨(R u71 Z320 71),(R Z5770 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1232 u120 120),Z2472,(R Z4796 u120 120)⟩,⟨⟨Z484,(R Z6865 u108 108),Z484,Z484⟩,(R Z1604 u127 127),(R u57 Z3033 57),(R Z5039 u120 120)⟩,⟨⟨(R u7 Z713 7),(R (R Z7358 u28 28) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1885,Z3517,(R (R Z5360 u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5633 u115 115),Z88,Z88⟩,⟨Z1079,(R Z7740 u28 28),Z1079,Z1079⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z337 7),(R (R Z5832 u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z4839 u100 100)⟩,⟨⟨(R u107 Z535 107),Z6976,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u1 Z1672 1),Z3322,(R Z5241 u114 114)⟩,⟨⟨Z771,(R (R Z7446 u28 28) u80 80),Z771,Z771⟩,Z1951,Z3642,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5666 u100 100) u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1128 u94 94),Z7775,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2255,(R Z4543 u120 120)⟩,⟨⟨(R u1 Z392 1),Z6757,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1391 u123 123),Z2826,(R Z4864 u117 117)⟩,⟨⟨(R Z593 u80 80),(R Z7027 u108 108),(R Z593 u80 80),(R Z593 u80 80)⟩,Z1726,Z3382,(R Z5271 u114 114)⟩,⟨⟨(R u65 Z851 65),Z7494,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1986 7),Z3729,(R (R Z5451 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5466,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z7547,Z864,Z864⟩,(R u7 Z1995 7),Z3756⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5687 u100 100) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z7788,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2295,Z4623⟩,⟨⟨(R u65 Z418 65),(R Z6775 u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1428 84),(R u63 Z2836 63),(R Z4880 u120 120)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z7097 u28 28),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z1743,Z3390,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5496 u114 114) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z7612,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2044,Z4022⟩,⟨⟨Z295,(R Z5729 u120 120),Z295,Z295⟩,Z1184,(R u107 Z2428 107),Z4774⟩,⟨⟨Z470,(R Z6841 u28 28),Z470,Z470⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z2941 57),(R Z4992 u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z7275,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1822,Z3471,Z5344⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5610,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z7705,Z1023,Z1023⟩,(R u121 Z2115 121),Z4227⟩,⟨⟨(R u71 Z326 71),(R (R Z5779 u115 115) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1265 121),Z2488,(R Z4808 u115 115)⟩,⟨⟨Z489,Z6910,Z489,Z489⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u63 Z3231 63),(R Z5204 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z7379 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3525,Z5375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5640 u114 114) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7749 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z4443⟩,⟨⟨(R u7 Z342 7),(R (R Z5847 u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1339 u94 94) u122 122),Z2632,(R (R Z4845 u100 100) u117 117)⟩,⟨⟨Z548,(R Z6995 u28 28),Z548,Z548⟩,(R u65 Z1698 65),Z3352,(R Z5250 u100 100)⟩,⟨⟨Z780,(R Z7456 u80 80),Z780,Z780⟩,Z1963,Z3661,(R (R Z5409 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5470 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,Z7581,Z884,Z884⟩,(R u71 Z2010 71),Z3866⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z7798,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4661 u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z6789 u80 80) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1434 84),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R Z623 u29 29),(R Z7195 u80 80),(R Z623 u29 29),(R Z623 u29 29)⟩,(R (R Z1761 u100 100) u114 114),Z3420,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5588 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u115 115),(R Z7627 u108 108),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2054,Z4079⟩,⟨⟨(R u7 Z306 7),(R (R Z5740 u114 114) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1202,(R u107 Z2438 107),(R Z4781 u120 120)⟩,⟨⟨Z477,Z6856,Z477,Z477⟩,(R u63 Z1562 63),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5005⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7300 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1829,Z3489,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5614 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1047 u29 29),(R Z7723 u108 108),(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u121 (R u107 Z2123 107) 121),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z330 71),(R Z5818 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u93 Z1274 93) 121),(R (R (R Z2506 u80 80) u108 108) u110 110),Z4828⟩,⟨⟨Z493,(R Z6934 u80 80),Z493,Z493⟩,(R (R Z1655 u80 80) u94 94),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5216 u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R Z7413 u28 28) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1923 u117 117),Z3548,(R Z5379 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5656 u100 100),Z141,Z141⟩,⟨Z1114,(R (R Z7755 u28 28) u108 108),Z1114,Z1114⟩,(R u107 Z2228 107),(R Z4485 u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z6721 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1363 u28 28) u155 155),(R (R (R Z2740 u54 54) u61 61) u181 181),Z4852⟩,⟨⟨Z555,Z7009,Z555,Z555⟩,(R u65 Z1704 65),Z3359,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z7463 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1972 u110 110),Z3690,(R Z5437 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5484 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z7591 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2018 71),Z3931⟩,⟨⟨Z270,(R (R (R Z5699 u100 100) u115 115) u120 120),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z7804 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z452,(R Z6808 u28 28),Z452,Z452⟩,(R u124 Z1439 124),Z2888,(R Z4940 u100 100)⟩,⟨⟨(R u93 Z644 93),(R Z7250 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1765,Z3427,(R Z5315 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5594 u100 100) u117 117),Z35,Z35⟩,⟨(R u84 Z1008 84),(R Z7663 u108 108),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2078 u100 100),(R Z4107 u117 117)⟩,⟨⟨(R u7 Z317 7),(R Z5765 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1207 u20 20),Z2459,Z4789⟩,⟨⟨Z481,Z6862,Z481,Z481⟩,(R u93 Z1582 93),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5032 u117 117)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z7346,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R (R Z1839 u52 52) u164 164),Z3503,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5628 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R Z7736 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2136,(R Z4357 u120 120)⟩,⟨⟨Z334,(R (R Z5824 u114 114) u117 117),Z334,Z334⟩,(R u121 (R u93 Z1280 93) 121),(R u57 Z2515 57),(R Z4834 u117 117)⟩,⟨⟨(R u107 Z523 107),Z6964,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u1 Z1663 1),Z3317,Z5236⟩,⟨⟨Z761,(R Z7437 u80 80),Z761,Z761⟩,Z1931,Z3633,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5660 u100 100) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1124 u94 94),(R (R Z7763 u28 28) u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u71 Z370 71),(R Z6727 u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1379,(R u126 Z2818 126),Z4860⟩,⟨⟨Z564,(R Z7018 u108 108),Z564,Z564⟩,Z1718,Z3376,(R Z5265 u120 120)⟩,⟨⟨(R u65 Z845 65),(R (R Z7470 u80 80) u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1977,Z3725,(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5490 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z7596 u28 28),Z907,Z907⟩,(R u71 Z2023 71),Z3983⟩,⟨⟨Z290,(R Z5714 u120 120),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z7823 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2401,Z4736⟩,⟨⟨Z461,Z6831,Z461,Z461⟩,(R u93 Z1487 93),(R (R (R Z2902 u54 54) u64 64) u184 184),Z4956⟩,⟨⟨Z654,(R Z7268 u108 108),Z654,Z654⟩,(R Z1790 u43 43),Z3445,(R Z5323 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5602 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7690 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R (R Z2082 u100 100) u120 120),Z4194⟩,⟨⟨(R u71 Z321 71),(R Z5771 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4801 u100 100)⟩,⟨⟨Z485,(R Z6870 u108 108),Z485,Z485⟩,Z1606,(R u124 (R u116 Z3115 116) 124),(R (R Z5042 u114 114) u115 115)⟩,⟨⟨(R u7 Z714 7),Z7365,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1888,Z3519,Z5363⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5634 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z7741 u28 28),Z1082,Z1082⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4427⟩,⟨⟨(R u7 Z338 7),(R (R Z5838 u114 114) u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4841 u100 100)⟩,⟨⟨(R u107 Z538 107),(R Z6978 u108 108),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1689 65),Z3323,(R Z5243 u117 117)⟩,⟨⟨Z772,(R (R Z7448 u28 28) u80 80),Z772,Z772⟩,Z1953,Z3644,(R Z5400 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z5668 u100 100) u117 117),Z194,Z194⟩,⟨Z1129,Z7776,Z1129,Z1129⟩,Z2257,Z4561⟩,⟨⟨(R u1 Z396 1),Z6759,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1392 u123 123),(R u63 Z2827 63),(R Z4865 u120 120)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z7031 u108 108),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,Z1729,Z3384,(R Z5273 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7524 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1987 7),Z3732,Z5454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5467 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R Z7561 u108 108),Z869,Z869⟩,(R u7 Z1996 7),Z3757⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5688 u100 100) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z7791 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2310,(R Z4635 u117 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z6783 u28 28) u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u124 (R u84 Z1429 84) 124),(R u63 Z2842 63),(R Z4885 u117 117)⟩,⟨⟨Z599,(R Z7132 u28 28),Z599,Z599⟩,Z1756,Z3412,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5500 u115 115) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z7613,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2047,(R Z4030 u115 115)⟩,⟨⟨Z296,(R Z5732 u114 114),Z296,Z296⟩,Z1191,Z2429,Z4776⟩,⟨⟨Z472,(R Z6843 u28 28),Z472,Z472⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u57 Z2945 57),(R Z4995 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z7283 u108 108),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1823,Z3472,Z5345⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5611 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R Z7708 u108 108),Z1024,Z1024⟩,(R u121 Z2117 121),(R Z4239 u117 117)⟩,⟨⟨(R u71 Z327 71),(R (R Z5780 u115 115) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u93 Z1268 93) 121),(R (R Z2501 u108 108) u110 110),(R Z4809 u117 117)⟩,⟨⟨Z490,(R Z6922 u28 28),Z490,Z490⟩,Z1641,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5210 u100 100)⟩,⟨⟨(R u7 Z723 7),Z7383,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u117 117),Z3545,(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5644 u115 115) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z7750 u28 28) u108 108),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R Z2187 u110 110) u122 122),(R Z4455 u117 117)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1340 u94 94) u122 122),(R (R Z2634 u52 52) u179 179),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨Z550,(R Z6996 u28 28),Z550,Z550⟩,(R u65 Z1700 65),Z3353,(R Z5251 u100 100)⟩,⟨⟨Z782,(R (R Z7457 u80 80) u108 108),Z782,Z782⟩,Z1966,Z3663,(R (R Z5412 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5481,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R Z7588 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2012 71),Z3868⟩,⟨⟨Z247,(R (R (R Z5694 u100 100) u114 114) u117 117),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z7799 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4663 u120 120)⟩,⟨⟨(R u65 Z431 65),Z6794,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u124 (R u84 Z1435 84) 124),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4894 u115 115) u117 117)⟩,⟨⟨(R u93 Z628 93),(R Z7217 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R Z1762 u100 100) u114 114),Z3422,(R (R Z5299 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5590 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z7636,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2055,Z4083⟩,⟨⟨(R u7 Z312 7),(R (R Z5747 u117 117) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1203 u20 20),(R u107 Z2440 107),Z4784⟩,⟨⟨Z478,Z6857,Z478,Z478⟩,(R u63 Z1563 63),(R u121 Z2961 121),(R Z5009 u120 120)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z7322 u28 28),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,Z1831,Z3498,(R Z5349 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5625,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R Z7727 u108 108),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u121 (R u107 Z2125 107) 121),(R Z4299 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z5819 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1276 121),Z2507,Z4830⟩,⟨⟨Z514,(R (R Z6936 u28 28) u80 80),Z514,Z514⟩,(R (R Z1656 u80 80) u94 94),(R u126 (R u124 Z3302 124) 126),(R Z5218 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z7416 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,Z3550,(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5657 u100 100) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,(R (R Z7759 u28 28) u108 108),Z1118,Z1118⟩,(R u107 Z2233 107),(R Z4487 u100 100)⟩,⟨⟨(R u71 Z364 71),Z6723,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1364 u28 28) u155 155),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4853 u114 114)⟩,⟨⟨Z557,(R Z7012 u108 108),Z557,Z557⟩,Z1706,Z3372,(R (R Z5255 u100 100) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z7464 u80 80) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1974 u110 110),Z3691,(R Z5438 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5485 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z7592 u28 28),Z895,Z895⟩,(R u71 Z2019 71),Z3947⟩,⟨⟨Z271,(R (R (R Z5702 u100 100) u117 117) u120 120),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z7808 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z453,Z6810,Z453,Z453⟩,(R u124 (R u84 Z1440 84) 124),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4942⟩,⟨⟨Z647,(R Z7252 u28 28),Z647,Z647⟩,Z1771,Z3428,Z5317⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5595 u100 100) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7667,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R Z2079 u100 100) u120 120),(R Z4111 u120 120)⟩,⟨⟨(R u71 Z318 71),(R Z5768 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u84 Z1219 84),Z2461,Z4792⟩,⟨⟨Z482,Z6863,Z482,Z482⟩,(R u93 Z1590 93),(R u63 (R u57 Z3029 57) 63),(R Z5033 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z7355 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,Z3505,(R (R Z5358 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5629 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z7737 u28 28) u108 108),Z1076,Z1076⟩,Z2151,(R Z4359 u120 120)⟩,⟨⟨(R u7 Z335 7),(R (R Z5825 u114 114) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1288,(R u57 Z2516 57),(R Z4835 u120 120)⟩,⟨⟨(R u107 Z526 107),Z6965,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u1 Z1666 1),Z3319,Z5237⟩,⟨⟨Z768,(R (R Z7444 u28 28) u80 80),Z768,Z768⟩,Z1937,Z3635,(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5664 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z7765 u28 28) u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z387,(R Z6754 u28 28),Z387,Z387⟩,(R Z1389 u123 123),(R (R (R Z2821 u114 114) u117 117) u120 120),Z4861⟩,⟨⟨Z574,Z7024,Z574,Z574⟩,Z1723,Z3378,Z5269⟩,⟨⟨(R u65 Z847 65),(R (R Z7479 u80 80) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),Z3726,(R (R Z5448 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5491 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),Z7598,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2030,(R Z4002 u100 100)⟩,⟨⟨Z291,Z5725,Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z7837 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2404 63),Z4741⟩,⟨⟨Z462,Z6832,Z462,Z462⟩,(R u93 Z1490 93),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4958⟩,⟨⟨Z657,Z7272,Z657,Z657⟩,(R (R Z1814 u100 100) u115 115),Z3446,(R Z5324 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5604 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z7692 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2083,Z4195⟩,⟨⟨(R u71 Z322 71),(R (R Z5774 u114 114) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1239 57),(R (R (R Z2477 u46 46) u64 64) u176 176),Z4803⟩,⟨⟨Z486,(R Z6874 u108 108),Z486,Z486⟩,Z1614,(R u124 (R (R (R Z3120 u108 108) u122 122) u123 123) 124),(R Z5196 u100 100)⟩,⟨⟨(R u7 Z716 7),Z7370,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1893,Z3521,Z5366⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5635 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z7743 u28 28),Z1088,Z1088⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4429⟩,⟨⟨(R u7 Z339 7),(R (R Z5839 u114 114) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4842 u100 100)⟩,⟨⟨Z540,Z6979,Z540,Z540⟩,(R u65 Z1692 65),Z3326,(R Z5244 u120 120)⟩,⟨⟨Z774,(R (R (R Z7449 u28 28) u80 80) u108 108),Z774,Z774⟩,Z1954,Z3645,(R (R Z5403 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5669 u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z7777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2260,Z4563⟩,⟨⟨(R u1 Z398 1),(R Z6760 u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1422 84),(R u63 Z2830 63),Z4876⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z7058 u28 28),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,Z1732,Z3385,(R Z5274 u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z7526 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1990 7),Z3750,Z5456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19365 ok19365)
