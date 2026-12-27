import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328907308) (lf 57349) (lf 57349)) (node (lf 125906229436579) (lf 1080958476085575724) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 136347495776352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445818463007429755056) (lf 91269800181786) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13490069641) (lf 7114276871) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 8486403092794760036404) (lf 95119232770189) (lf 95119232770189)) (node (lf 778319) (lf 1130514567211335702) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 108863462883376) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 7896071238244798824472) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 1116992771199860790) (lf 12282405043) (lf 12282405043)) (node (lf 6107521051) (lf 16846143582) (lf 6107521051) (lf 6107521051)) (lf 3211569)) (node (node (lf 103914386186381) (lf 85768349892636) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1116998268757999680) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108013067185963174) (lf 7305703363693911605260) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3457381))) (node (node (node (lf 1204357) (lf 100064618610742) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8412679162496524402732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 1130493675550572552) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 96767761055776) (lf 1728691) (lf 1728691))) (node (node (lf 9731940485) (lf 131948912394247) (lf 9731940485) (lf 9731940485)) (node (lf 3154468903) (lf 98963160825908) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1130493677161185312) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3178765) (lf 111063962566726) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 1026904284635807768) (lf 47832447000599) (lf 47832447000599)) (node (lf 12617949348) (lf 109957605818426) (lf 12617949348) (lf 12617949348)) (node (lf 105784551419033653416149022) (lf 1130525565817438282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473723)) (node (node (lf 6375858207) (lf 8855337961075482624028) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620096835744) (lf 109958277103688) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 132506789388489) (lf 765702099425329172) (lf 132506789388489) (lf 132506789388489)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 7114014731) (lf 2483101701) (lf 2483101701)) (node (lf 15637717129) (lf 8486529189186280128556) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 1130494775330652172) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 104464611000356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 6641602569237720039448) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 100062672142390) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 1130514568150859812) (lf 14430134467) (lf 14430134467)) (lf 3211543)) (node (node (lf 18143619768329) (lf 774704901707366428) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 126450683084858) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504023779) (lf 90169080578056) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 88521156264080) (lf 1080949679992864796) (lf 88521156264080) (lf 88521156264080)) (node (lf 1613893) (lf 117654858498134) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 84672461881366) (lf 1941733) (lf 1941733)) (lf 3408255))) (node (node (node (lf 73735) (lf 109957605818375) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 963869282075623476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906414733) (lf 2056212) (lf 15906414733) (lf 15906414733)) (node (lf 1941693) (lf 7453376409769309945894) (lf 1941693) (lf 1941693))) (node (node (lf 5436219409) (lf 8855247886883911794712) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 963870381855916086) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650887) (lf 1130512369530224682) (lf 16577650887) (lf 16577650887)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8855337980866691924032) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474179749) (lf 6051207673089068548108) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 15235080355) (lf 819749694074175532) (lf 15235080355) (lf 15235080355)) (node (lf 1876165) (lf 125351439925338) (lf 1876165) (lf 1876165)) (node (lf 13503521123394619293742) (lf 108861718052886) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 1116976279532273688)))) (node (node (node (node (lf 548869) (lf 94567328989228) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 864785692898099244) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1080989262411546724) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 8191120065332397817882) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 131950724382810) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 8412679166894570913844) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130493676758532122) (lf 13893198023) (lf 13893198023)) (node (lf 3416479) (lf 7305793455477668479024) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 8486367048604578218008) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1035927976967716918) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1130514569895690302) (lf 745501) (lf 745501)) (lf 3391797)) (node (node (lf 846764701413228684) (lf 7379562406379015110684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 1035933474525855808) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108012517094375590) (lf 122055186694156) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851))) (node (node (node (lf 1335431) (lf 109960491499578) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 9150548925446248644652) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 16845438984) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 111061412429856) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 6346382606463792283672) (lf 10537246853) (lf 10537246853)) (node (lf 385063) (lf 8855464075059188760628) (lf 385063) (lf 385063)) (node (lf 16174948553) (lf 16845635616) (lf 16174948553) (lf 16174948553)) (node (lf 3293453) (lf 114362765934666) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546404981246148614) (lf 1116976278525394968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 117653784674362) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967029966) (lf 138004280361054) (lf 14967029966) (lf 14967029966)) (lf 3350935)) (node (node (lf 53330676293663) (lf 8486466129995403804700) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570601027) (lf 1035937872572366920) (lf 5570601027) (lf 5570601027)) (node (lf 136905372803273) (lf 792726996127137812) (lf 136905372803273) (lf 136905372803273)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 105559156588555) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881714614408) (lf 8855473077860397006892) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12175328513094792527882) (lf 1130507969470382092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924214) (lf 15570599972) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 774702705234247704) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 7896071254737473241142) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 1130500274633703462) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 88520954929289) (lf 8412490002516081475612) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 1035953265466703930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 96766150443016) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 1335331) (lf 1035913683316555804) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1026938369899003990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 925803) (lf 87970996813846) (lf 925803) (lf 925803)) (lf 100064618266635))) (node (node (node (lf 1122439) (lf 117656804655190) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 1035926877187293236) (lf 95668988559498) (lf 95668988559498)) (node (lf 129755929673868) (lf 138002668584980) (lf 129755929673868) (lf 129755929673868)) (node (lf 17249018097) (lf 108863060230186) (lf 17249018097) (lf 17249018097))) (node (node (lf 14026940557) (lf 7379517368183718068248) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 963870382929657910) (lf 16174817457) (lf 16174817457)) (node (lf 9076798001593970114710) (lf 138004279935018) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211559)) (node (node (lf 10403070090) (lf 7379517370382741323804) (lf 10403070090) (lf 10403070090)) (node (lf 35738356211743) (lf 8486466149786613104704) (lf 35738356211743) (lf 35738356211743)) (node (lf 1062977070777794724) (lf 7305586270103599759372) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490135)) (node (node (lf 1351717) (lf 819749696221659180) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 1080990361923141722) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507057856721) (lf 15570485270) (lf 132507057856721) (lf 132507057856721)) (lf 85771235835932)))) (node (node (node (node (lf 286731) (lf 864790088797028359) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 7896107278036934131756) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1117019159479009382) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 122056126218266) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 126450683084811) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 98962489688116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 16845586458) (lf 1712209) (lf 1712209)) (node (lf 3547567) (lf 108864402407486) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 900803494800850968) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856932) (lf 963875879145439290) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 1130514570298343492) (lf 53332690034775) (lf 53332690034775)) (lf 3359031)) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 963880277863219272) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638257893) (lf 1044943974596919308) (lf 15638257893) (lf 15638257893)) (lf 3244399))) (node (node (node (lf 1597579) (lf 6442926087) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 94565114265644) (lf 11879637157) (lf 11879637157)) (node (lf 15638012101) (lf 1130517864806744072) (lf 15638012101) (lf 15638012101)) (node (lf 974935) (lf 8191210140623480274976) (lf 974935) (lf 974935))) (node (node (lf 139271) (lf 7379400274593406222360) (lf 139271) (lf 139271)) (node (lf 12819243183) (lf 1116991671688314932) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360086160) (lf 1130517866417356832) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3244303) (lf 15570960464) (lf 3244303) (lf 3244303))) (node (node (lf 819738705199775878) (lf 1080947480969609240) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100617327796375) (lf 117654858416186) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223393) (lf 76974940848136) (lf 6510223393) (lf 6510223393)) (lf 3522881)) (node (node (lf 35736342700049) (lf 1026906483659063324) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 117654187360342) (lf 13624713411) (lf 13624713411)) (node (lf 9150666052579048063176) (lf 12751192084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1026926274868150283) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7379517383576880857140) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 1130525561656688652) (lf 14027415749) (lf 14027415749)) (node (lf 16712130793) (lf 7305703377987562766374) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214731789) (lf 8855211858086892765208) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 8486367065097252634678) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 1130514568285077542) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195163)) (node (node (lf 87971199107208) (lf 6715425576528734748700) (lf 87971199107208) (lf 87971199107208)) (node (lf 11584834533905444192282) (lf 1080990361923141690) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 195719848542276) (lf 111059801817096) (lf 195719848542276) (lf 195719848542276)) (lf 3244363)) (node (node (lf 2886000675) (lf 7084360466799689891884) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 9150621006130030886998) (lf 1614019) (lf 1614019)) (node (lf 925775) (lf 91269531746326) (lf 925775) (lf 925775)) (lf 864774700399067160))) (node (node (node (lf 1122313) (lf 1035945571368353878) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 7896071253637961613364) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1130493676490096662) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 15570649130) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 8486322012608304431128) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1035927976699183158) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 1130514568956166192) (lf 16711868569) (lf 16711868569)) (lf 3162411)) (node (node (lf 2214830107) (lf 8412535038512355262492) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372719) (lf 1035933474257322048) (lf 106115691372719) (lf 106115691372719)) (node (lf 7986798631) (lf 7305604284502109274124) (lf 7986798631) (lf 7986798631)) (lf 3211615)) (node (node (lf 55528894341157) (lf 819749697295401004) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1117024657037197402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419314353) (lf 7674737329858134196246) (lf 141303419314353) (lf 141303419314353)) (lf 1035913685531148316)))) (node (node (node (node (lf 548899) (lf 1026919677798285323) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 900814490588217388) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477224663142137864) (lf 137997836255240) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056403) (lf 7453376403172240179226) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 125351439925259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1080962874132348980) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 1130514567479771162) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 108864805060676) (lf 3227913) (lf 3227913))) (node (node (lf 10182836929063844724740) (lf 8412679151501408124952) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366241173668) (lf 1035933474257109050) (lf 103366241173668) (lf 103366241173668)) (node (lf 6376087639) (lf 1130517868967493702) (lf 6376087639) (lf 6376087639)) (lf 3522871)) (node (node (lf 4228112411) (lf 900805693421453340) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151792) (lf 1080973869248626760) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 136904835915977) (lf 891797393312530452) (lf 136904835915977) (lf 136904835915977)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 125351036928011) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815463) (lf 1035922479141093420) (lf 15637815463) (lf 15637815463)) (node (lf 14027399305) (lf 1130485979237498892) (lf 14027399305) (lf 14027399305)) (node (lf 7986667575) (lf 7305658340891777351716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 8412417942723020161048) (lf 1187979) (lf 1187979)) (node (lf 855780697969082534) (lf 100061598400566) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5839151123) (lf 1130500274499485732) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 8191291228506517274698) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 8855464059666025971736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 7114276922) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181475939) (lf 87970057289736) (lf 7181475939) (lf 7181475939)) (lf 3227973)) (node (node (lf 87046201075363972919787536) (lf 1116978477548650524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 1080981565830021206) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 13959299092) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 105562445267008) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 8412535051706494795828) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906463885) (lf 137999715434516) (lf 15906463885) (lf 15906463885)) (node (lf 2056429) (lf 111061815083046) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 7896017195049270280216) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 900819987072614454) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 1130500274902138922) (lf 14430134423) (lf 14430134423)) (lf 3326235)) (node (node (lf 50031738724379) (lf 7896017197248293535772) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 900825484630753344) (lf 12685058221) (lf 12685058221)) (node (lf 195719848296484) (lf 8191246156226359771144) (lf 195719848296484) (lf 195719848296484)) (lf 3178833)) (node (node (lf 12013838499) (lf 810742497369554988) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 7114326106) (lf 15369576645) (lf 15369576645)) (node (lf 7181492271) (lf 96767089967126) (lf 7181492271) (lf 7181492271)) (lf 1026904286984699928))) (node (node (node (lf 9740205143286557491204) (lf 125353654517850) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351104630041640972) (lf 8486367063997741006900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 16845553686) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 8191264189316566958122) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 83568923983896) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 1026920777310273590) (lf 3557187603) (lf 3557187603)) (node (lf 16711753881) (lf 16845881406) (lf 16711753881) (lf 16711753881)) (lf 3309867)) (node (node (lf 2214830101) (lf 864776894657544220) (lf 2214830101) (lf 2214830101)) (node (lf 105565935550638) (lf 1026926274868412480) (lf 105565935550638) (lf 105565935550638)) (node (lf 128108608643239) (lf 90169349013516) (lf 128108608643239) (lf 128108608643239)) (lf 3514795)) (node (node (lf 12148056227) (lf 94564442914860) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 1117018059967332448) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153054011597586608) (lf 87971265249306) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 90117) (lf 1026915279751708683) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 1116987273641410604) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 1117024657037197408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 7305658335394219212826) (lf 974947) (lf 974947))) (node (node (lf 13490135177) (lf 9060565082) (lf 13490135177) (lf 13490135177)) (node (lf 103915460059277) (lf 8855337974269622157364) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 1130517865746268182) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 114361021104176) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 864774697379168280) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 2056424) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 103914654638221) (lf 1026906483658801180) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 8486529200181396406336) (lf 175926223028256) (lf 175926223028256)) (node (lf 1044962122311188646) (lf 108861046964236) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506533))) (node (node (node (lf 1335429) (lf 100064887046198) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 8486466138791496826924) (lf 12282290339) (lf 12282290339)) (node (lf 128107132035271) (lf 1130494775062216712) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126035161941164210) (lf 104464342564896) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537279629) (lf 136348770959466) (lf 10537279629) (lf 10537279629)) (node (lf 4228243499) (lf 1080962874132398132) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1130494776672829472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 114362497499206) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 1035911484024766488) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1035937872303685690) (lf 1499191) (lf 1499191)) (node (lf 14967029966) (lf 138004280197194) (lf 14967029966) (lf 14967029966)) (lf 3506491)) (node (node (lf 1318945) (lf 963856088204754972) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1080973869248675912) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 792723697592205332) (lf 16175145189) (lf 16175145189)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 9329000506) (lf 4630585349) (lf 4630585349)) (node (lf 15637815433) (lf 1026915280154820652) (lf 15637815433) (lf 15637815433)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 108862657576996) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 6715389545532692463640) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 1080963973643714614) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1130517866685792292) (lf 14430134419) (lf 14430134419)) (lf 3227927)) (node (node (lf 18143619751945) (lf 7895981168451274506268) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220062870) (lf 7114326074) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789635) (lf 91268592222216) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 105563922071704) (lf 1116978477548699676) (lf 105563922071704) (lf 105563922071704)) (node (lf 55530236715075) (lf 1080981565830070358) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 7010456384819777716246) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 188423) (lf 109960223260744) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 98962086772788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756332376260) (lf 138001460477972) (lf 129756332376260) (lf 129756332376260)) (node (lf 140754267504828) (lf 1044943976341749798) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 9731940489) (lf 9150395792063801491480) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 963870382258569270) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 1130514568553513002) (lf 14430036119) (lf 14430036119)) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 8855247889082935050268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 963875879414054976) (lf 35738356244527) (lf 35738356244527)) (node (lf 1062977070778040516) (lf 6272568601973985820684) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359063)) (node (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 1613957) (lf 1080989262411497562) (lf 1613957) (lf 1613957)) (node (lf 1974385) (lf 111060741341206) (lf 1974385) (lf 1974385)) (lf 810733704162213916)))) (node (node (node (node (lf 286727) (lf 1116987274916986924) (lf 286727) (lf 286727)) (node (lf 15369412773) (lf 8412580083304722071596) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 1117018059967381604) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 104463939911706) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 125351037239303) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 8486466143189543338036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1130494776270176282) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 7453376415266868084784) (lf 3449251) (lf 3449251))) (node (node (lf 945853788618670227) (lf 864774698452910104) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 819754100241744018) (lf 9150620988537844842550) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794653) (lf 1130517868430622782) (lf 794653) (lf 794653)) (lf 3424565)) (node (node (lf 103364630364300) (lf 7896071240443822080028) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691421857) (lf 1080969471202246720) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404901) (lf 15570403340) (lf 132506789404901) (lf 132506789404901)) (lf 3441003))) (node (node (node (lf 1597575) (lf 9060433978) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 94564443177004) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147913) (lf 1130507969201946632) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 6641530511643681980440) (lf 11610988677) (lf 11610988677)) (node (lf 516143) (lf 1035926877456089140) (lf 516143) (lf 516143)) (node (lf 14027399313) (lf 1130507970812559392) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 122059347443786) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 1026904284635856920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 117654187327546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967029966) (lf 6051162634893771505672) (lf 14967029966) (lf 14967029966)) (lf 3375425)) (node (node (lf 35736342732825) (lf 963856089278496796) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 8855473093253559795784) (lf 5033746499) (lf 5033746499)) (node (lf 16712081641) (lf 11408850964) (lf 16712081641) (lf 16712081641)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 105562445135936) (lf 2483200005) (lf 2483200005)) (node (lf 127554490237064) (lf 1080958476085968940) (lf 127554490237064) (lf 127554490237064)) (node (lf 12175328519692063694858) (lf 1130512367516958732) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 25233924214) (lf 93469628776486) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837190414745734) (lf 8412490000317058220056) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11216124826914795126800) (lf 864791190053584950) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 16845684774) (lf 47834326425623) (lf 47834326425623)) (lf 3408153)) (node (node (lf 10805780631) (lf 8486276978811053899804) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 125351439925306) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 104462731952136) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490121)) (node (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 1459221259681832964) (lf 8855464093750886432854) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7584178255) (lf 6272631657866327261206) (lf 7584178255) (lf 7584178255)) (lf 117656804573195))) (node (node (node (lf 1237127) (lf 117654187327499) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1080962874132086836) (lf 1417261) (lf 1417261)) (node (lf 129756332327052) (lf 138003608223764) (lf 129756332327052) (lf 129756332327052)) (node (lf 17249018049) (lf 111062083518506) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715081) (lf 819738701105381400) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 9150548930943806783542) (lf 16174686353) (lf 16174686353)) (node (lf 1761481) (lf 16845766704) (lf 1761481) (lf 1761481)) (lf 3227943)) (node (node (lf 1286173) (lf 7896026204447548293148) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 963875880487796800) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 29140078338083) (lf 819749696624312364) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 1117019159478976602) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057856689) (lf 8191210135125922136086) (lf 132507057856689) (lf 132507057856689)) (lf 85771235885084)))) (node (node (node (node (lf 548875) (lf 98962086723595) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 900814489514475564) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477224663142154308) (lf 9150666050922397696102) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023635) (lf 15570518042) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 131950455947360) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1026919677798596660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1130507970409906202) (lf 53331750412361) (lf 53331750412361)) (node (lf 3383707) (lf 111063425695806) (lf 3383707) (lf 3383707))) (node (node (lf 29139004497941) (lf 8855337958876459368472) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856916) (lf 105559156588602) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338139) (lf 1130517868833275972) (lf 6510338139) (lf 6510338139)) (lf 3408183)) (node (node (lf 4228128799) (lf 8486367050803601473564) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 109957605965896) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803303) (lf 10066509844) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 1335443) (lf 9060483130) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 1080958476085837868) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 1130525561388253192) (lf 13490495625) (lf 13490495625)) (node (lf 974903) (lf 1044939577892519968) (lf 974903) (lf 974903))) (node (node (lf 253969) (lf 7895909108658213191704) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 864791188308705334) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 15571075166) (lf 3260687) (lf 3260687))) (node (node (lf 963853893275631750) (lf 1116976278525444120) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642742935) (lf 6443188282) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 9126969352) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3547567)) (node (node (lf 53330676293657) (lf 1035913683048022044) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 1026938369496268886) (lf 14161584323) (lf 14161584323)) (node (lf 7181459531) (lf 13153894420) (lf 7181459531) (lf 7181459531)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 1035933474257108999) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 7896026217641687826484) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027415693) (lf 137998775795732) (lf 14027415693) (lf 14027415693)) (node (lf 17249018089) (lf 104464745218086) (lf 17249018089) (lf 17249018089))) (node (node (lf 3288473613) (lf 810731499703140376) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 864791191127326774) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 1130517866820010022) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244315)) (node (node (lf 1269787) (lf 810733698726395932) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 131948912394298) (lf 12953559221) (lf 12953559221)) (node (lf 195719848542244) (lf 114358336749576) (lf 195719848542244) (lf 195719848542244)) (lf 3260747)) (node (node (lf 3422871587) (lf 7379508371979579588652) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 1080981565830152278) (lf 15369543875) (lf 15369543875)) (node (lf 925743) (lf 7305658333195195957270) (lf 925743) (lf 925743)) (lf 83572212580376))) (node (node (node (lf 9739988966106397196292) (lf 6443188235) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 864790090541957172) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1130494776001740822) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 7305766430581369323562) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 819738702179123224) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 100062672404534) (lf 3691421747) (lf 3691421747)) (node (lf 2040009) (lf 1130517867491098672) (lf 2040009) (lf 2040009)) (lf 3195179)) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 105560230543424) (lf 105565935550638) (lf 105565935550638)) (node (lf 6912794663) (lf 87970325725196) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 55528894275589) (lf 8855256905078282829868) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 1035953265466703968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789224625) (lf 8191246163922941165590) (lf 132506789224625) (lf 132506789224625)) (lf 85771235967004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791193341919286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8855337969871575646252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 1130485978969063432) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056371) (lf 8191264180520473935898) (lf 2056371) (lf 2056371))) (node (node (lf 9887580933094851559428) (lf 1080989263955099748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 1116991671688183860) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 1130517866014703642) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260681) (lf 114362363281476) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931262867980292) (lf 8486466127796380549144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12617949362) (lf 105560230330426) (lf 12617949362) (lf 12617949362)) (node (lf 6376087583) (lf 1130525565549002822) (lf 6376087583) (lf 6376087583)) (lf 3359035)) (node (node (lf 6375596059) (lf 900805693824106524) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151776) (lf 1117002666804461640) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016103) (lf 10737680404) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 1089541) (lf 126452897726522) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 94565114314796) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 1130488178260787212) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 8486204919017992585240) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 100062001053750) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 16845668388) (lf 1761491) (lf 1761491)) (node (lf 3195157) (lf 1044957172897398858) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 1035911484293300248) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 131948912263226) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6778806339) (lf 7674566185375712411656) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 88521223381137) (lf 1026906483659112476) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 1117010363385856086) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 14898937876) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1080969471201902603) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 8855256909476329340980) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906513093) (lf 137999849668628) (lf 15906513093) (lf 15906513093)) (node (lf 2056381) (lf 114360350015526) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 810731502253277208) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 900819987475267638) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 16845717546) (lf 14967038151) (lf 14967038151)) (lf 3391773)) (node (node (lf 50031738740763) (lf 810733700873879580) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 900825485033406528) (lf 12685058205) (lf 12685058205)) (node (lf 128108474425541) (lf 9395404812) (lf 128108474425541) (lf 128108474425541)) (lf 3211601)) (node (node (lf 15235063971) (lf 8412526040109193527340) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 131948912312410) (lf 13490495621) (lf 13490495621)) (node (lf 876623) (lf 7305703369191469744150) (lf 876623) (lf 876623)) (lf 1026904287253135384))) (node (node (node (lf 9740205143287027277830) (lf 126452897726554) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 8855301945472603127860) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 1130507970141470742) (lf 647243) (lf 647243)) (node (lf 3252619) (lf 8191291210914331230250) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 83569326637080) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1035927976699232310) (lf 3959873587) (lf 3959873587)) (node (lf 136353804779672) (lf 16845946950) (lf 136353804779672) (lf 136353804779672)) (lf 3391789)) (node (node (lf 10477894764999764770828) (lf 900805692213379100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819284142) (lf 1035933474257371200) (lf 12819284142) (lf 12819284142)) (node (lf 135805324288199) (lf 91268860657676) (lf 135805324288199) (lf 135805324288199)) (lf 3375461)) (node (node (lf 15369281699) (lf 1026915279751823404) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 1080990361923141728) (lf 127008023044291) (lf 127008023044291)) (node (lf 1085497268139327664) (lf 7010483408616565243930) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 94564040146951))))) (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 7379562415175108132908) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093574) (lf 1035953265735155812) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974899) (lf 93468823470106) (lf 974899) (lf 974899))) (node (node (lf 7379382255801213173892) (lf 7114276875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1130525562327777302) (lf 14027448519) (lf 14027448519)) (node (lf 3326211) (lf 122057602613296) (lf 3326211) (lf 3326211))) (node (node (lf 14161207443) (lf 864774697781821464) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1026920777712959542) (lf 12148170899) (lf 12148170899)) (node (lf 12765570287405265141786) (lf 1130511271360757822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 87971467575436) (lf 85769020981276) (lf 87971467575436) (lf 87971467575436)) (node (lf 1441187619047604256) (lf 1026926275271098432) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 111060070252556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539301))) (node (node (node (lf 1597573) (lf 1026920777309929483) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 963864885371519020) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 1130496974085505032) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023543) (lf 107762877497376) (lf 2023543) (lf 2023543))) (node (node (lf 11611021453) (lf 1117024658043895920) (lf 11611021453) (lf 11611021453)) (node (lf 385067) (lf 1116991671688233012) (lf 385067) (lf 385067)) (node (lf 16174948559) (lf 1130496975696117792) (lf 16174948559) (lf 16174948559)) (node (lf 3244301) (lf 122059079008326) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 83569997987864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 109958276907066) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827030) (lf 1130525566220091472) (lf 1827030) (lf 1827030)) (lf 3522875)) (node (node (lf 53328528793629) (lf 963856088607408156) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 1117002666804510792) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 11006148628) (lf 16712016101) (lf 16712016101)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 131948912001035) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 8855464070661142249516) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577650871) (lf 114360215797796) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 774702702684110872) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 1116992771199549494) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728709) (lf 1130525563267301412) (lf 1728709) (lf 1728709)) (lf 3277079)) (node (node (lf 1261025489527685140) (lf 774704903854850076) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 131948912312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 105563922071696) (lf 8486529180390187106332) (lf 105563922071696) (lf 105563922071696)) (node (lf 55530236715013) (lf 1117010363385905238) (lf 55530236715013) (lf 55530236715013)) (node (lf 1941677) (lf 7305604289999667413014) (lf 1941677) (lf 1941677)) (lf 3539327))) (node (node (node (lf 319495) (lf 109960491696200) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 98962489425972) (lf 95669055742090) (lf 95669055742090)) (node (lf 114362766885004) (lf 138001997414420) (lf 114362766885004) (lf 114362766885004)) (node (lf 778303) (lf 96768432144426) (lf 778303) (lf 778303))) (node (node (lf 10805715085) (lf 819738698957897752) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8412679167994082541622) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650839) (lf 1130517867088445482) (lf 16577650839) (lf 16577650839)) (lf 3195173)) (node (node (lf 10470252682) (lf 819740897981153308) (lf 10470252682) (lf 10470252682)) (node (lf 35738356244511) (lf 963875879816708160) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062977070778040484) (lf 6493929530858903093260) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408215)) (node (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 1117018059967332442) (lf 15369543813) (lf 15369543813)) (node (lf 7583965233) (lf 114359276273686) (lf 7583965233) (lf 7583965233)) (lf 819740903416971292)))) (node (node (node (node (lf 548871) (lf 819754091852234763) (lf 548871) (lf 548871)) (node (lf 15369281669) (lf 864785693569187884) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 9150666049822886068324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 108861986488346) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 614411) (lf 125353386082400) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 8855401024664405458996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 1130496975293464602) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 1044943977012838448) (lf 3482023) (lf 3482023))) (node (node (lf 15944596496403) (lf 8855301930079440338968) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 1080963973644107830) (lf 1482805) (lf 1482805)) (node (lf 191321466421276) (lf 1130525565012131902) (lf 191321466421276) (lf 191321466421276)) (lf 3473717)) (node (node (lf 103364831715468) (lf 864776896402423836) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115691323553) (lf 9150666030031676768320) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835916005) (lf 7305766414088694906892) (lf 136904835916005) (lf 136904835916005)) (lf 3457387))) (node (node (node (lf 1204363) (lf 6040272907) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 1026915279752085548) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1130512367248523272) (lf 14027399365) (lf 14027399365)) (node (lf 8121147447) (lf 122056528871456) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611119757) (lf 6715317487938654404632) (lf 11611119757) (lf 11611119757)) (node (lf 11879702699) (lf 8855473082258443518004) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 1130512368859136032) (lf 16174948497) (lf 16174948497)) (node (lf 3162383) (lf 15570911306) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 1035911484024815640) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 1026938369496236090) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 6272523563778688778248) (lf 6510338081) (lf 6510338081)) (lf 3408193)) (node (node (lf 53328528777241) (lf 8855401011470265925660) (lf 53328528777241) (lf 53328528777241)) (node (lf 6644359235) (lf 1080973869248757832) (lf 6644359235) (lf 6644359235)) (node (lf 16175145161) (lf 999892582073188372) (lf 16175145161) (lf 16175145161)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 105562176749632) (lf 4630683653) (lf 4630683653)) (node (lf 127555161342088) (lf 819754092120686644) (lf 127555161342088) (lf 127555161342088)) (node (lf 99740291233317385788735498) (lf 1130514566540247052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924214) (lf 7305676356389798494246) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 8486276976612030644248) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 864791190456238134) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (lf 3490073)) (node (node (lf 10268893321) (lf 774704904928591900) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814563866) (lf 1080989262411497530) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 2885984291) (lf 1080949679992946716) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 1035945569153761366) (lf 13490495683) (lf 13490495683)) (node (lf 925799) (lf 6493992586751244533782) (lf 925799) (lf 925799)) (lf 819738704125280280))) (node (node (node (lf 1368199) (lf 1026938372113596502) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1116991671687921716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130488178931875862) (lf 1695823) (lf 1695823)) (node (lf 17248952513) (lf 114360618450986) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879456905) (lf 819738701508034584) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 100062001315894) (lf 132504104607889) (lf 132504104607889)) (node (lf 2040023) (lf 1130507971886301232) (lf 2040023) (lf 2040023)) (lf 3260711)) (node (node (lf 18143888236565) (lf 819740900128636956) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341815) (lf 105559559454784) (lf 4228341815) (lf 4228341815)) (node (lf 6913024071) (lf 84671790792716) (lf 6913024071) (lf 6913024071)) (lf 3490139)) (node (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 131948912394330) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057660081) (lf 7305793441184017317910) (lf 132507057660081) (lf 132507057660081)) (lf 1026906486007955484)))) (node (node (node (node (lf 286739) (lf 98965106982964) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 900814489917128748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477220814650114056) (lf 1117024657037197418) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023603) (lf 8191210137324945391642) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 136348502524000) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1035926877187555380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1130511268944838682) (lf 62127843434569) (lf 62127843434569)) (node (lf 3178761) (lf 122058542137406) (lf 3178761) (lf 3178761))) (node (node (lf 83417800140907063963435012) (lf 963853889181499416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 105559559241786) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338135) (lf 1130525565414785092) (lf 6510338135) (lf 6510338135)) (lf 3424567)) (node (node (lf 6375612447) (lf 864776897476165660) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1026930672914874440) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404873) (lf 10334978068) (lf 132506789404873) (lf 132506789404873)) (lf 3309935))) (node (node (node (lf 1597587) (lf 6442926091) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 1116987273641672748) (lf 15637733541) (lf 15637733541)) (node (lf 128106595131529) (lf 138004279656456) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 702645110793535512) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 900819985864540214) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130494776941264932) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 8191264200311683235902) (lf 3293455) (lf 3293455))) (node (node (lf 7896026202252887867526) (lf 8486529178191163850776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 125351037190202) (lf 135802505322663) (lf 135802505322663)) (node (lf 1859683) (lf 82472499068936) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 87045020344130017658339344) (lf 85769021243420) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 1035945568885227606) (lf 15235326147) (lf 15235326147)) (node (lf 7181459499) (lf 13288128532) (lf 7181459499) (lf 7181459499)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 105560230330375) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 819754094268170292) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906463941) (lf 137999044263956) (lf 15906463941) (lf 15906463941)) (node (lf 140754200477928) (lf 107763280150566) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5435957261) (lf 7084360455804573614104) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 8855301946572114755638) (lf 12953460911) (lf 12953460911)) (node (lf 14967038163) (lf 1130525563401519142) (lf 14967038163) (lf 14967038163)) (lf 3277083)) (node (node (lf 32437673631771) (lf 7084360458003596869660) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 136347495776314) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 122054918258696) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293515)) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 125351037239386) (lf 15369543875) (lf 15369543875)) (node (lf 876647) (lf 6494019608349008805910) (lf 876647) (lf 876647)) (lf 83571944194072))) (node (node (node (lf 79791760533807327459983364) (lf 9328918618) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 864790090944610356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 663631) (lf 1130496975025029142) (lf 663631) (lf 663631)) (node (lf 3195139) (lf 8191210146121038413866) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 8855256894083166552088) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1080963973643976758) (lf 3959857203) (lf 3959857203)) (node (lf 1646745) (lf 1130525564072607792) (lf 1646745) (lf 1646745)) (lf 3244331)) (node (node (lf 1946378261) (lf 819740901202378780) (lf 1946378261) (lf 1946378261)) (node (lf 12886466742) (lf 1080969471202115648) (lf 12886466742) (lf 12886466742)) (node (lf 13208400238163494748198) (lf 7010483400919983849484) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 900814488306401324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 125351439925344) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419117745) (lf 1044943975268007958) (lf 141303419117745) (lf 141303419117745)) (lf 1080949681536499740)))) (node (node (node (node (lf 1106053) (lf 963870384875814966) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 963864884297777196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 1130488177992351752) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 90170691190816) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 126450951569415) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1026919677798645812) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1130525562596212762) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293449) (lf 122058944790596) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 8855401009271242670104) (lf 1237015) (lf 1237015)) (node (lf 12148162724) (lf 1116998268757737530) (lf 12148162724) (lf 12148162724)) (node (lf 6376054863) (lf 138004280164422) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 4228112407) (lf 8486403079600620503068) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 1026930672914923592) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257865) (lf 855771894291628052) (lf 15638257865) (lf 15638257865)) (lf 3539313))) (node (node (node (lf 872488965) (lf 126453166161978) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 1080958476085887020) (lf 11879620745) (lf 11879620745)) (node (lf 15638012041) (lf 1130491476795719692) (lf 15638012041) (lf 15638012041)) (node (lf 16712130775) (lf 96768029491236) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 702645111867277336) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 1026920777309962294) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 1130507971080994852) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 18143619768341) (lf 8855473066865280729112) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161190) (lf 136347495645242) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 106113677893785) (lf 1035913683048071196) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 1026938369496318038) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 1900564) (lf 1974509) (lf 1974509)) (lf 3359103))) (node (node (node (lf 882795696314450053) (lf 963880277192015879) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 90067113590792198824411146) (lf 864790088797077556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027366541) (lf 138000118136852) (lf 14027366541) (lf 14027366541)) (node (lf 2105581) (lf 122056931524646) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 8412526029114077249560) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 8486403093894271664182) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 1130507971483648042) (lf 16577716439) (lf 16577716439)) (lf 3178785)) (node (node (lf 50031738707987) (lf 810733701276532764) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 8486403099391829803072) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 855760899175251980) (lf 125909316706469) (lf 125909316706469)) (lf 3244369)) (node (node (lf 11476983971) (lf 8855247897879028072492) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 136347495694426) (lf 15369576645) (lf 15369576645)) (node (lf 876591) (lf 104463671476246) (lf 876591) (lf 876591)) (lf 1035911486239457304))) (node (node (node (lf 9731907717) (lf 126450683035659) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 9150449850652492824628) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130511268676403222) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 1044957170749915178) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1026904284635545624) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 100062672453686) (lf 3691405347) (lf 3691405347)) (node (lf 6376087579) (lf 16845979722) (lf 6376087579) (lf 6376087579)) (lf 3522861)) (node (node (lf 88521223397517) (lf 963856087936090140) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 105560230592576) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 93467883945996) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 99517413499043) (lf 1035922479140782124) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 1117019159478976608) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153054011597390000) (lf 7305631313796454940698) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 94567328858156))))) (node (node (node (node (node (lf 286725) (lf 94565113888779) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 864785692495446060) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 8855473108646722584676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 7305676349792728727578) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 9329000538) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 963869282746941492) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 1130491477735243802) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 15570698288) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 8412580072309605793816) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8855464076158700388406) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 1130512370872401982) (lf 794715) (lf 794715)) (lf 3375413)) (node (node (lf 103364831715482) (lf 1080949679992553500) (lf 103364831715482) (lf 103364831715482)) (node (lf 175926222913568) (lf 8855464081656258527296) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108013067185733798) (lf 114358605185036) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457383))) (node (node (node (lf 1204359) (lf 1080963975187660854) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 8855401020266358947884) (lf 12282355879) (lf 12282355879)) (node (lf 15638012103) (lf 1130500272620437512) (lf 15638012103) (lf 15638012103)) (node (lf 991351) (lf 108862389141536) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 1117024658312331376) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 8486529193584326639668) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 1130500274231050272) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260685) (lf 15570878534) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 1080947480969560088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 1080973869248479290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827022) (lf 138004280246352) (lf 1827022) (lf 1827022)) (lf 3309887)) (node (node (lf 53328528793625) (lf 8412679153700431380508) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 8855464086054305038408) (lf 5033730115) (lf 5033730115)) (node (lf 15638241481) (lf 11140382740) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 900825487919087680) (lf 2483134469) (lf 2483134469)) (node (lf 127555161342116) (lf 1035922479409578028) (lf 127555161342116) (lf 127555161342116)) (node (lf 12175256455500754599946) (lf 16845471756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 122056797306916) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 774702704831594520) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 7379562420672666271798) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1720516) (lf 1130496976098770982) (lf 1720516) (lf 1720516)) (lf 3293463)) (node (node (lf 1261025489527668744) (lf 774704904257503260) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576050203) (lf 136347495694394) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 93467615510536) (lf 15504007363) (lf 15504007363)) (lf 3408201)) (node (node (lf 105563922038928) (lf 8855464061865049227292) (lf 105563922038928) (lf 105563922038928)) (node (lf 1459205866317692932) (lf 8486529212276024311894) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584178279) (lf 8191048005539336503318) (lf 7584178279) (lf 7584178279)) (lf 83571943604235))) (node (node (node (lf 581639) (lf 1035937874786959432) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 1026919677798334516) (lf 94569476931722) (lf 94569476931722)) (node (lf 129756332376204) (lf 138002265882644) (lf 129756332376204) (lf 129756332376204)) (node (lf 210014640521278) (lf 107763548586026) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11879456909) (lf 7084369463003828371480) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 8486466144289054965814) (lf 12953460881) (lf 12953460881)) (node (lf 122609976533143) (lf 1130525563669954602) (lf 122609976533143) (lf 122609976533143)) (lf 3162407)) (node (node (lf 85772310036618) (lf 7084369465202851627036) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362592315) (lf 8412679173491640680512) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 82472767504396) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 7896026213243641315372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 126450951569498) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 122055857782806) (lf 202317723467824) (lf 202317723467824)) (lf 85765799510027)))) (node (node (node (node (lf 155659) (lf 98959939239947) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 9150449846254446313516) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1080990361923174502) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 114359544709146) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 126452897726560) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 9150548929844295155764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999913480378728646) (lf 1130500273828397082) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3514795) (lf 107764890763326) (lf 3514795) (lf 3514795))) (node (node (lf 29138736029715) (lf 900803494398197784) (lf 29138736029715) (lf 29138736029715)) (node (lf 29140480991253) (lf 900825483422728250) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 138004280098878) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 2214846491) (lf 864776896805077020) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 963880277460566088) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659657) (lf 1044939576550342668) (lf 128108608659657) (lf 128108608659657)) (lf 3162479))) (node (node (node (lf 1335435) (lf 9328869434) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1035922479141044268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1130514566271811592) (lf 114912455598217) (lf 114912455598217)) (node (lf 974951) (lf 15570567200) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 702645108646051864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1080962874132480052) (lf 11879702695) (lf 11879702695)) (node (lf 132505178546321) (lf 1130514567882424352) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211535) (lf 122059750096976) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 83569998037016) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1035945568885194810) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 53330676293661) (lf 85768350154780) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 9150666034429723279432) (lf 13356277955) (lf 13356277955)) (node (lf 16712016073) (lf 11811553300) (lf 16712016073) (lf 16712016073)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 105559559241739) (lf 4630814725) (lf 4630814725)) (node (lf 127555161325704) (lf 7084369478396991160372) (lf 127555161325704) (lf 127555161325704)) (node (lf 113263322349706) (lf 1130517865075179532) (lf 113263322349706) (lf 113263322349706)) (node (lf 3080313) (lf 96768163708966) (lf 3080313) (lf 3080313))) (node (node (lf 1140957193) (lf 774702705905336344) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 8412580088802280210486) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 1130512369261789222) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162395)) (node (node (lf 10805780617) (lf 8855211860285916020764) (lf 10805780617) (lf 10805780617)) (node (lf 1414162721943142426) (lf 126450951569466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 55531981545509) (lf 108860778528776) (lf 55531981545509) (lf 55531981545509)) (lf 3195211)) (node (node (lf 6644080675) (lf 810742494819418156) (lf 6644080675) (lf 6644080675)) (node (lf 13490495683) (lf 8855473100950141190230) (lf 13490495683) (lf 13490495683)) (node (lf 7584145455) (lf 90170020102166) (lf 7584145455) (lf 7584145455)) (lf 83571943882776))) (node (node (node (lf 1630343) (lf 1035945568885194763) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1130491477466808342) (lf 5436465227) (lf 5436465227)) (node (lf 141303889133760) (lf 122057199960106) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 14026940553) (lf 8412535036313332006936) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 1026920777310224438) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761433) (lf 1130512369932877872) (lf 1761433) (lf 1761433)) (lf 3309863)) (node (node (lf 18143888236557) (lf 819740900531290140) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 1026926274868363328) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024039) (lf 7010456379322219577356) (lf 6913024039) (lf 6913024039)) (lf 3178845)) (node (node (lf 29140078338053) (lf 8486322023603420708908) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687883331) (lf 136347495776346) (lf 56630687883331) (lf 56630687883331)) (node (lf 141303419314385) (lf 7453376400973216923670) (lf 141303419314385) (lf 141303419314385)) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 1026919677798285319) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154248) (lf 1130480481410842632) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2056419) (lf 7305793443383040573466) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 136347495694347) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 98963160776756) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1130512368456482842) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 15570812990) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 963853889584152600) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996995749) (lf 1026926274868150330) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510338079) (lf 1130514570432561222) (lf 6510338079) (lf 6510338079)) (lf 3506487)) (node (node (lf 2080595991) (lf 8855301932278463594524) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 109958277054536) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16175145191) (lf 855768595756695572) (lf 16175145191) (lf 16175145191)) (lf 3408241))) (node (node (node (lf 1597603) (lf 9328918586) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 1026915279752134700) (lf 11879637129) (lf 11879637129)) (node (lf 15638077641) (lf 137998104690700) (lf 15638077641) (lf 15638077641)) (node (lf 7986798647) (lf 91270471270436) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 702645111196188696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 963870381587251254) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1130496975964553252) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 1044946177512521798) (lf 3326223) (lf 3326223))) (node (node (lf 963870386017198214) (lf 1026904285038542872) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322647) (lf 126450683035706) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483)) (lf 3195205)) (node (node (lf 87046200935750735069642768) (lf 1080949679992815644) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 117654858448982) (lf 13624729795) (lf 13624729795)) (node (lf 7181262891) (lf 13556596756) (lf 7181262891) (lf 7181262891)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 105560230330379) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 819754094670823476) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713357) (lf 137999446966292) (lf 13624713357) (lf 13624713357)) (node (lf 2105595) (lf 108862791794726) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 7379508360984463310872) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 9150449851752004452406) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 138004279902246) (lf 14430134471) (lf 14430134471)) (lf 3293467)) (node (node (lf 50029725442067) (lf 7379508363183486566428) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 1117024657037197370) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 15570370568) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667)) (node (node (lf 11476967587) (lf 810742496966901804) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 126450683084890) (lf 1646789) (lf 1646789)) (node (lf 7181492303) (lf 93468555034646) (lf 7181492303) (lf 7181492303)) (lf 83572212629528))) (node (node (node (lf 9740205138888510980100) (lf 125351037190155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 8412580087702768582708) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 3219847) (lf 1044943976610185258) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 864774695634288664) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 1116992771199811638) (lf 3557187619) (lf 3557187619)) (node (lf 2039961) (lf 138004279984176) (lf 2039961) (lf 2039961)) (lf 3260715)) (node (node (lf 18143888187405) (lf 8855256896282189807644) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466734) (lf 1116998268757950528) (lf 12886466734) (lf 12886466734)) (node (lf 128108608643271) (lf 7305631306099873546252) (lf 128108608643271) (lf 128108608643271)) (lf 3490145)) (node (node (lf 11611185315) (lf 94564040261676) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 1080989262411497568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011597586640) (lf 8191264178321450680342) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138821) (lf 100062001020935) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 963864884700430380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147973) (lf 1130491476527284232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859763) (lf 91270202834976) (lf 1859763) (lf 1859763))) (node (node (lf 9887652997285959254020) (lf 1080990361923141643) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 401455) (lf 1035926877187604532) (lf 401455) (lf 401455)) (node (lf 12396716465226540187664) (lf 138004279803930) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3326217) (lf 15570862148) (lf 3326217) (lf 3326217))) (node (node (lf 47830836387863) (lf 83569326899224) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366241173668) (lf 109957203165242) (lf 103366241173668) (lf 103366241173668)) (node (lf 6376054815) (lf 1130517869235929162) (lf 6376054815) (lf 6376054815)) (lf 3440955)) (node (node (lf 6375596055) (lf 900805694495195164) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231053472) (lf 1035937872303882312) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136905372803301) (lf 891800691847462932) (lf 136905372803301) (lf 136905372803301)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 9060565050) (lf 1409359877) (lf 1409359877)) (node (lf 15637815461) (lf 1116987273641721900) (lf 15637815461) (lf 15637815461)) (node (lf 8560226109437932765320) (lf 1130493675819008012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712130743) (lf 7305703376888051138596) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 8855139800492854706200) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 1035927976698921014) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 1130512369127571492) (lf 1728659) (lf 1728659)) (lf 3162391)) (node (node (lf 13745439023113) (lf 6715389547731715719196) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161174) (lf 125351037239354) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181459523) (lf 6493992579054663139336) (lf 7181459523) (lf 7181459523)) (lf 3227975)) (node (node (lf 106113677893777) (lf 85769021292572) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 1035945568885276758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 127556100014100) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 1105927) (lf 109960223211592) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 900818886352912436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 138000520839188) (lf 15906513037) (lf 15906513037)) (node (lf 2105533) (lf 15570616358) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 8486313005409049673752) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 8855337975369133785142) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 1130511270018580522) (lf 14967038103) (lf 14967038103)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 900825485704495168) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 891789696731086860) (lf 130307766132933) (lf 130307766132933)) (lf 3293521)) (node (node (lf 12013854883) (lf 9150395803058917769260) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 1035953265466703962) (lf 13490495621) (lf 13490495621)) (node (lf 843855) (lf 107762206408726) (lf 843855) (lf 843855)) (lf 83571944275992))) (node (node (node (lf 13490004101) (lf 126453166162010) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059301) (lf 900818887963639860) (lf 103915460059301) (lf 103915460059301)) (node (lf 647239) (lf 1130512368188047382) (lf 647239) (lf 647239)) (node (lf 3285391) (lf 107763951239216) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 83569997725720) (lf 5570224147) (lf 5570224147)) (node (lf 3959840787) (lf 1080963973644025910) (lf 3959840787) (lf 3959840787)) (node (lf 6107586587) (lf 16846028880) (lf 6107586587) (lf 6107586587)) (lf 3178801)) (node (node (lf 103914654638235) (lf 85767947239452) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 1080969471202164800) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108013067185963206) (lf 96766418878476) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3424613)) (node (node (lf 125905692565667) (lf 94565114003500) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 131948912394336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153054011328954544) (lf 7305649328194964455450) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 94564442800135))))))
set_option maxRecDepth 524288 in
private def p31473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195c0588fc3087217f4693889f181e2fa45a885db08663efc15a8c8d19c2337c0ad83a5016e0fcc3588fc98f4e1cfa7e3c2b519b53efe7aa837706f60df419182cd0dfe19cc35686e7016e087c7df4d278bca10f46934fc3881210e47dec08b1f82183c30b8589053e196432b85fd1f7a3f0c68986e70dd619cc33d86ff0d623f142f28d191936349423f819b016d3f166078b5104ae0b2a7e1c08b053e334c6458cd508ea17940cd8c0f16a202dc12b86b50e0a0b2a7e0c06500ce333a7dec08b053e3ef423a85e5181e2fa45a8825705961bfc33986ad0dce02dc6898fbf82b6322a7deccd31a32344c23f8fbc81630efc0588cea9f7b1bbc341874307e60fd41d584c91a3e02d6245852a816303840588051011e0a7c7dc80b50872339466982b5043a3eee0e482689f7302c414f80b51996344e0e8821c816b038406e80b501621bbc341874319f610241f983a5087232c47758d129f6f0eac1f94fb589c610127d9c25716a13ec632d86570c36183c1a083a106e93ebe01982689f5b019410d8f570392336415a82689f533dec6534fa589ce14aa7cec0550109330e6788f0719dd202607981c6900b0eac22443bf856e0efc7ba8fa910120ddc1bd8333045633ac32b865b07420df405982a5011601b4623826f100a0b1c37f87010ce619dc37886a319863b6c0798f9d01963dac241816b0132001c022825f0b6e319a661c6590cae17f47d685e51906349c0cb82351936330c7b5816b1f493eb652485d5149520267d483bf1eea3d6415b806d1f5a0ddc1bd8333045633ac623837d04de002c23684750902201406580f30a4e3492402c8090baa20127d6c2b70cb6195c7a4400b811609bc069800a9f573c1c68d4fa9877e3dd47ac8cda9f4f01cc00281249f4b034c0238fa381320b1c7d0c6a30f721c027cfc0951f33120c0654f7f9efe02da7cbc7a70d853e563618f818f4e1ac27bfc6b307a73bec09243bf856e3e041df808f1efe01b432d865706ee0dec065837d07420ccc7bd83d304d63e52382c6830e093e5632c86571f323e547cb8f9d1db6122c2fe8f9f032e320c64085e50b6e2d4c0ad8bec9f3f08d464f4f9d9f3a32740cf8c6c9f3b065c0cd8c849f333e646754f9b80120fca7cccf9308da002c06c8233046a30d2005c29f058e3d4c37f800b00c6019c3398c7518fe1bc4783825f0b6e32027c9c089011632327c1c0e101b230c21e9c1d500ae196c32c861b0c32185c18d810b042a3bdc11a83d30ac50efe15b808f1efe01b432d86570c3618647c1837706f60df41998f810742032c7bd810b1f26336c63c8ceb19220a940cb808908da186430b80631ea6038406c8cff1852014424184851dee11741df4f97991e065c63b4f95991a065c63a4f9399d63e4665d826d19b53e3e3a784489f1b1edc35f4f8b80c6010406b81411f1301cc7c3c0b71e9f3d3c34a4f858f261b527c1c2b704460dea7c0c65b0cae03947a44f7f83ba09a27bec29b00ca02dc7a986b106fa19ec1ba86eb0646086a7b0cf610dcd3dee0be8f6a9ef31edc3734f778f721b427bac65b0cb20a4414a8093056a3dce0eb82688ea71edc39d467f8f721aba006c1610da21b5433b867f0d5e1d4c05b800d088d3dc6158838d06ed3dbe36e81b69e97196c32b8f4a9edb0ddc065837d08da06d405b8f4f0db93dae04881649e9b186c307806b00da0d047a64f698ce61a540394f6784361b143c986ec9ecb04940398f638d7e3d863db86949ebf1ee435d4f5d80a23bc27acc0931eb11e263dd87889eb71bbc05b86830d693d6615a82649eab02447aa4f5783a2086a7aac10102d13d4e1638f51816e1bfc7a7c7b70d593d36062837a8f3302f41bd468d8d1a1e627a5c0bd01da3d261d083769e8f0f842b14f458456160238cc09102d11a4634887189e433c8438d4f4383be078431147bd8f7a3cb27a0c6271e761ef634987bc9e7f028c2354f3d8c52192279dc6270ccd3c7678e871a9e7319341898f378f561c263dd87088d171eb4345872f07011d8e3b186938d261ea43264f3586020c6a792cf2506ed3cce3348f318b561952797c6270c993cb631986669e5706cc1c14f2987060ca4793c72b0e231efc3884f25819214a2385c70b07061a2c3974f238f7a3c863df87069e3f0bcc189494982420ca23d1c50b12911b363d1860c8d1f1a3c3664f1d8f7e1ea278dc68b0e2a0ca278cc7bf0ec53c5e78a862285db1ebc38542d985da0b640654f15806600d42a54f138c723c4609084d0858b0b140d883869e1f0acc1314f0d8b820f842314735878e006c39a87b70ce13c2e319836b064d3c2615a82629e0f025424483b7089d3c161a983189e070b2c3738f018f6e1bfa77fc0bf03813bf63a08efb8f261b1277cc5770af6188a77bc0c3018e00e277ac1d903b6188a779c06f09120ffa778c06901e6053c21c80849ddf121c2914eed81d605240e04eeb81d601a40a7843301093ba676d8ede9dcf02ec0e24ee5890e12c2771c0f105dd3b863db87589dbf30bc2818c329dbb1214037841b075e100276dc4870a4d10be03480ef085e021276cc485084a0ffa76bc6191dab0d5c3314ed38c96154c768c7ab1d9f1eec3be4ecd8b8a198a765c7bf0f793b26315864c9d8f18b43264ec5897a12fc01c4ec38582179a760c2fb06c20d2275fc1dd056608ba75ec3ed0825) (ReplayFast.packedGroup 6 0x1d3c375821d0ba30064223442b81260ad413282691f8607dc123842b0a2f3dd4035865b0cb2195c02880e3048202141468149056a3d220d2c0b104b63d54675829f077e069428b85b7113a322c2e88cd4913b022c03281d11a26097c3c8c6e90dcf1ee437945d1877e33ac05881a50a2e16dc23d825101160a7c32d86590c2e183c0cd850311022f9c5188581051a09042e880b70d6219ec66586eb1a25174606c8c288a2f022c12d8f071eaa01ac64c8cd11a42066c0e884811efa033406e80e101b2034c6578d1f185e3134161c14900a2109404241a58116096c7838f55053e09bc0d285e30bca0b0c28b8c9919a234840cd80651a2612047ad451b9f021baa28bc47b0b6e1b9c28b80650ba2220228bc47b0b6e1b9c0458fbf0a2e19ec3758d1319a6335c0748485084612c228bc6b1016e145c28d8bd88dcf022c6288cd51a4a0194689845d0dd2345433b83a71f1d069612d8f55053e069423d85b70bc21e4433d86eb0dce3354402c0651a251b9e32c8657100a17e42cb889d0dce2f9a402c8a117da1b9e68985d18a06322a0d2c26f04da09ac045825b1e0e3d5414f8c4d193233446608d2100ca344c02b848103361ba437586770cf61b443588791016e17840708257034a347a12dc48d1f4906960478f071eaa32640748485015e3e940b58d210336057c07d8c6681633d54675829f077e196432b86170c1e16240588cdf034a096c13685d10dce17e42fe8453100a16dc12b8d1719822c8c1208c2f08ba103468848059fae3f045f385e10f2219ec3758d131916140466845d181163f0414f85e51f7a0b0c12b8be7139617442298805016e056c28d8edb193920160458fc10d5e1ac433b867b0e9e1bac6898ccf100a33424e5c08b1f82334c68c8c9b1a2611fc7ea86ea8dcf3ecc607425b834a337c04583bf1f82183c30b85891eaa33ac14f86590cae096c64581d11a261b9c37486730cee1bfc379825f0b6e326422985fd193603842f28fc484b7196466f825b034a022c1df8fc10c1e185c2c48ceb053e195c4fe85fd1396179466981d11a261ba433b86f30b92097a4e5c0ad139527f666f825b034a022c05883bf1f82183c30b85891eaa33ac14f80e908a63c0c7748cd103a2344c37486770de6097c2e489cb1f7227f2781c65b0cb20944146829f0cae178c2fc824113fa3ba62db850117cd27f66688c2f1a260364781425b834a337c04580b1077e183c30b85891eaa33ac32c8657145e27f45238fd904b616dc2ed85fd01d2114c6688c9902b605647be894b01b23ee477441a599be022c1df8fc10c1e185c2c48f5519d60a7c32d8f751f3a06247ee8fd104de034c51789fd148e252c12d81591916321c51c81a51ef93f460458c41187630f468980dd031e3d6a7cec0b119d63f447ce8fdd88ea120423f8d191db6346a7e8cf55019a03640698c171ddb3ee47764f9d9eea337c04583bf1f82183c30b85891eaa33ac14f8fdd017a02fc7ce826f0a4e3efe0458c41187631447e88d129f3b0a7c51789fd148e17247df4cdf877e3f047aa8ceb053e3e747e18cc719c2309423f80d919be310c01e873b081e33947ef80f31fb93f7e6218c8d1f263f346524fdd9eaa196c0a5818b03813f360c7816f016e026c7e5c6ad0f6e1a8266fcf9d077e3f0c6128ce11f9a103c2068ce508ba337a7e1c093056a09947e58f749f3b02c4035865b0cae3e7404982b504ca09a41bb8f750046038c042814907413e7605883bf1f82183c30b85891eaa33ac14f865b0cb2195c7c98cc7191a338423f8f9d01de3ee47e189cb0bf209041468cb70396087437386730dfe3f6c62180d304e60b2a7edc08f00a202ba7e3c94b12c207c44e24fc3853e196c32c8ce904820a3465b81cb043a1bac33d86b11f7a3f0c2e489c89f8705540ac80b7058628ba7dec5c9169d272e5f48b5102b2272a7dcc06b0cb63ee40428149030d3ee632d8fb780a2062a7cecce108fe3d547c980b1077e3f0430786170b1201ac675829f0cb2195c2fe8ce501c217945f48b5117563efc20580bd19be05347ce40b1877e3f0430786170b123d54675829f0cb2195c20480b11eea3d647c98fb71886331c67080d308fe1cec61284390bfa33942f28be916a23f1c7df473b807a227c03b821d0d2a0064339873b07e53ede7aa80b11eea10241df860f0c2e1624675829f1f6e3ee47e184a91f7a09bc7ecca47149317245244fbd9f8231046258c171a2611fc44f4fb981b2034c60b807f1f713ede7de80e101a6313a058c409077e183c30b85891eaa33ac0588fcb1f263f347db8f831f793ede229829f1fae3edc06c8c1d185e3ba42db8be69faf11ec23f8d169f6f3f047db8ccf192e345c68985b70dd62d3c5f38fd58cf6056c7e74fb79faa344c377889f0d0630bc3a18fb69fab322c66885b707562d3c5f383f302b63f4e3a28687816e1a1c35b489f8dce1bbc33986830d2a1d0c44f4fcd877e3f2c7e0860f0c2e16247aa8ceb053e331c6708c2508fe03647e6845319c60eac1f9873b0e8619cc34186950dde01dc003821c9fa31bac0cd867b1f9f1ac405b4fcd8cb2195c2fe8f9a9f97023c15a8265050209127cdcf83053e3e4c6468ce119ca309423f85e517d22d440ad8d27816e1ab435886730cf61a5439f889f9f3601da058c409077e3f0430786170b123d54675829f0cb2)) (q (ReplayFast.packedGroup 6 0x3d547c7837706820ba4115884396a617345a742ff9556094c17f8c90907f0dac56042ff8c36183c7aa833f158220fc17f8b1a907f20fc4218b390cb6195c32c839b05aa0b9c7bd80cb1686144c68084870916119a555c25300162aac6484cbd83d232f279bcf3706212aae7aa865b0c36183c32b8399067e2c6c38dcac105ff0dac67c42538c36183c129871b0f7e1c1c17f8c911eaa3e3c7ae834119d63e3c1158aaf06ee185c32c823104720ba42b28aab1f6207c47dfcc051f6b17346044fb38c62145433342ff85fe33e27d8c2f506213e7623d8d089f0702447c14f8f955e0dea7c1c26700661c627bec1c904cd094e12982ff99220db417f4cbd86221c3c39987b51d8d0bfe1af8f550c36183c19f8af30a0e2bf2129c34b069a0bfc17d82f504a63e3c7be8cbc834f037c05b81a7093932f61358c9318563d5463d8f9d1892038c7ed817d18c632ac09e8f5518f6038c7ed817d195606446318063024a1afc36287b70f261ae43768f831eae012c666823319793e76138826f197a08f46764f8f9efa324c7aa8c7b1f3a32ac7bd8c4918c6033c09f8f8e9f3b3d5463d80d702823e3e7c0806100e61a5c3dc86bb1f070244631811502d605927c0c03f18c53df66488aab955e3d745558376955f0ac40054aab9eaa196c30d860f19d60ba416a837b06360d041158aaf0b9a2aaa7a5c2fb06da0d2a61bc141027e315c7bd8c368d270bd41a586930e35323664685b719313b7e0758f4a983b3b7c60e4f5d8576002a7a8c0e31fb5316662c813d18e13d2665781911901347617a8d1c8cef19dc636818f18dd177e652818f032232347aa8c7487a70f4c03286b30dda02dc2ef82209e07097c05b867f0de53ba66718f0719c131f604982b504ca09a413581c91ef9311e0328f57043e15cc67048a18f4e1baa3a1cc7518ba309434cc13f02491a0e06c80d3182d19ee36f86738f4e1a622b6c0651141105e2db8cd08163018c05b8f950255002e1df8ceb0162105c33d800b19a110ae26484cd0a563352005cf07199e11fc63980630ada0a7c30d860f06820dd4161837d01920ad42158cc70016022c62080b708a61ab466986730bca1bfc166467b816233ac14f83bf0c36183c0328f4d06823ec41ba87990586030406482b51dd23c1c2278025006a0e8c1d887190cf631fc63e8c7508fe15cc68986ef0d061d0c1f98409081a306c0a780848cf73e4c783837d00ca0a7c66d8cfb1922074423f8573032e087400586eb188e19ec22986b119fe3bb607080b69dd3105c67e4d1d86223c841a54d118f7e1c6a66fc5731a3932fe1d8846a97a7021c139809c8adf3c1c2b749fd8622272e79b864a8cef06440cb8c86882f02c463c83bf01620b0c0648417033e145e2938d00882f0efc0588fb105860ad4060860f0c360d041ba837d0f32105c23d808d19d60a7c66d800b188e3dec64880fd0a2e3b6c68085030cee03647ae8c288cef07440328f7d016e09ac13686af197619dc02b86d1015e05ac0b04517877e02c416182b519b616dc20b847b011a33ac14f86590cae17f467f80e10bca145a450c03f00e510ae0cf852719a90b0e30d860f06820dea058c3bf01620b0c2158cfb110315cc665477d99a215cc68b42c38586105a3a3c7b90d451a267a882ca8adb03840698cd308a6310220bc3bf19950b0e1df8f550162105c21182c31f2615b47838cfc8adb15cc0e8806519d60a7c68b856d0baa097c37886f30ce619dc37f86e91eae0c8c1ba837d05920b1c2f280d30adf34642298c4a8adb15cc68e8ceb053e196432b826d04de32fc625824108a617f468c8f8308ea17942ea851783a201945f68b530e8e056c33980b70dfe1ac4166867b06fa1bac1ba83231ead108e6458c990ae63c1c64b441785863d54058856b077e196432b85b7082e322c2b98c9f192e096c64e85cd084617f45f6851909c62f4a211c06b084615ba20bc2c3016233ac1df835f082e3d547c985b70a2e335412d8ccf0ada16dc280865b0cb21a240f4826d051a28c228bc47b0ad601ac14f86590cae066c28185cd17da17e42fe85ad0a2e333c2b7c4851f69145e44083ab089a1d3c33b86af016e033406e80d919463bb46114417858616dc7aa8f93016233ac1af856f082e145c13685010d111d1e35686f1016e056c13046898cb2195c2e68bed0bf216ac2d18bef17c2154c79d8ecb0ef515c668c825b1a49145e0e880650b6e0a7c12f86f10de619cc33b86ff0dd23d5c191837506fa17341644417816215cc2b78571058616dc23d8f551f2633ac32c86570336140c2e68bed0bf217f42d585a30b5a12445f78be1172e228406c84171462145c614441784da154c3be86890e8e105a450c1d11efa09b476942c39eaa3e4c0588ceb053e0efc6638c8d00ca15cc6708f0704b60b0c6718ce708f6066c28180b70d5a1abc35886730cee19ec37f874f0dd6228410d832306ea0df42e682cc914315cc6708f0719c611ec2e841a580ae02ba058cf5519d60a7c1df80b11e0e096c0d2842b198e339c6468ce309020234161806504b6339c0cd88a1016e3d4c358837d0cf60dd43758323043d0b0e03580cd01ba038406c80d3194a339461282c31885228612d8ce70a06066c04680651eaa09ac45080b7019a038406c80d319ca30946218fdb084a3ee2450c08d00ca1abc35886770cf6) (ReplayFast.packedGroup 6 0x103c80dd01b07e1424e7fb823919d1423e15580890332349c84b908f2136140468b825b091a424c640509ba132333a847c093055602240cc8061016e1ac43d386eb0e7e1ab43db869507ce30fc668877d043a087c0e48019000e0c8c192826907ee01cc64080c50992423a61fc08900c202dc1d58c3f196a03242934cb581261abc3dc86750112018413481c903ae32d4020801b01f6316a61fc3ab0126018405b86b10f4e1cfc2b983f7099214ac064826903923d6a0abc0930112018405b8d27055a3fcc1b7826504d209ac0e48157187e42662468cc189b614aa61fc6ad0f6e1a84044907d1895055e0448061016e1abc3dc86750d5a1edc3508c3f008231446688c410756055a628c06118a130fe35787b90cea1ab43db86a1011201846608c3f075600f40abc1570131425e15580890332018405b86b10f4e1cfc6718cc7212a338412d848d212631d284ac061075615cc1fb904f09923bbc67250938a5603f419284c90161424614e82a7199141ae07e83250161349e27e8d009a2b0744628c5731eb520ee628808903320d1c41d4c51819e036c835483b854a34547838d1b08fe018405b86ad0f6e1a8441d8cf51a4e34a4692845321123142694c6570cb212442f285fd0baa2d4a41dcf071a2a346c23f82a500c202dc35687b70d2a1ac43d3873f0dd620ec11c8d2890770a9468d847f00c2185c3078cd50b1207442b9822110760fcc1fa8323064a00242648c8500ea423e09d81369a2b3c1c68d840d081e34542288d24a11b335430b860f1a361624845c573169d0dbe156836e82af055c00d508984de41f2843c5c7093d421611c857ea10741cc7b88cb0a1030c8c1bd5073812a41ca83fc0e708d541ce24180f520e6113a83ec03d013941de2b98d26a043035c06c9077195d0ace0308093056609a46688029006e07240eb82a9198202dc02086ad1eb61edc2b590210ef941ee11c8d22a09f11bc03083ab209d41e6030904f881e0fca662c061056609a466a81d7054e413c6624c4581b2033c62250779ee233c283ac3f100ea132409d8132a0e700ac06550718ad63d6a827c0b70082413a837c5f31a1d41b62f98d28a0d731442298d24a0d319946905067868e058a130cc7b1902098482050659fee336a831c4471dd141867838d0920bf16dc22550118cca404235bc6b7016d417664285031901416e1528ff70556337282cc7a70cf141561559054a0af341c6868f070a06342282ac2a519b940fe227903f076234127eacf9320aa058c07e8fd4a0ab0d1c81d5053847217da828c0b7209f1ab43db869500ed4136652816d18b9412e207813f00e9412609f8126a08f01840a08126a08b08e46815043991a094a820c5b7089940fe35687b70d2a0184021840d00ed3fee2978ffaa07b19cc3ae50378b6e40da130c2a3068e005c00c8163088a0982693c0611a4d40ee3328ce6a0733c1c69050378a022ce281ac141186d40ce0a08feaa0631ab405b502fa0260a7466e502d83a23d6a815cf071a0d40a615482ab19993eae7d58d20a0431a5481050278ae6344a812c5b716713d6e7ad821ca04716dc66e50218802102403b47a18f761e84306500986d6402280fcacb06da2c4a80cc0612031407606b807b80c201ea80dc4c90a4940660208072a02f183c30c808b010e02346528c4319c63ba47838453099a13a4672852f10d540560a08ca89f1301847c4501385460a646764f6980c23da2808c5b71a41403e01f8c5aa01b0dfc166500b8b6e336a7d3c52f09453d960308fa70ee61bbc10d8015000e3d927d3c0610d3a1b1c7d3451b8a36087a804c36715713da67b486aca00f33b41928c76a00b0ac41bd483f907e2c6a33fc01b016e19fc33a46f98ee61be2801ccb919b23dce0498f729fe7075c7f95001819212c23a2c06b09be04ca0afc1990112057a39cc7a70e711c9e0eb82908daf1ca43a2436f811e09f4132415f86de057c39387730dad3ffe7e580b69ffb1abc05b4ee1816e3b8424e4ffb816e128c770cee10d593fe666c834719d93fde04982b29feb3f741c34ff3812609ec1334ff18cf606d27f7c13f18c13fb633986a49fd703f40924fe9868e09727f3c2b106ed3f96045825c9fc70d9c1c04fe19eaa054238ec7bb0e3930de03080d7032206d40928f970dbd1bde3c986f682cb196c0488165031a025c7aa8c3718a6050c63742858ec21ca435541a5811e039c14281a49fbf3dc46474fdd8f5a1cba343c6870ec10ace0ee82b304d13f663b986809fab19946424f4f816e3d3c03a4fd1804201447e2c18d02cd1dae3dd876a8f5b1ebc3d64fc38d6a02da7c7cc931eaa31ea780cf711ee9327e63c8aab9eaa324217fc2f50625094e12982ff192233e47aa865b0cae2aac64f861b0c1e0cfa555c61b0c1e0cfc41fc37d155620fa64fc399193d1bc63788f01058d3d762f28b52993f2aac58d42ff8016094e129861b0c1e0bfc5578c911eaa3e3c1bb834105b60ba4115871b9496173452342ff85fe186c307871b19263d7416d8c9f15553d7638d8c9305fe186c307836d13e2327e19e8239193d2aae1b6836715a51c6e7aa82ff0c36183c19f871b05b62aac4f8471b8c36183c19f82ff0e362b4c555c36d19f11c6e17f836719f10bfe30d860f13fe0b6c1678b1b06ee32447aa833f0e35094e30d860f04a62aac17f8aaf1922))) (q (q (ReplayFast.packedGroup 6 0x345c22584470b6e002462542b38112066403080b70d5e1ee43a786ad0f6e1a54246848b02ae0acc68b90a5088d0ace044819920ed00ae0ab808900c200ac2268cc5056634346668d07033601bc7838d09205202dc35686af0f6e1ee434a874f088e0e8c00c90a508123f52662c47308de3eaa159c44d005640a462790791e0e02240cc8061016e1abc3dc874f02ae0acc8318d27198941ae2718132998b1abc3dc874f02ae02246625063881201bc044819900c20e8c00c8fd5a0e21002159cf070d5e1ee43a7815701123f546938f070d5e1ee43a7819902ae022483182ad088e0aca172c2ad05c930fe03080b70d5a1edc34a8077000e3d6a172c09304ca0b94065444d8056055c0448061018603242368c3f1a1a341c0cd8f071a1240a405b86ad0d5e1edc3dc86a10e9e111c004844d20bf417c66e444d86de09942268c48987f11b40158157011201840cc9029016e1abc3dc874f189e3c1c61f8cc51a4f41048344cc5892219642238d271dd130fe015806102ae11b40448199205202dc62786af0f721b4483c8cc508121ac43d386eb018e0e8c00b801902c60d1c61f84c9080615ac10e4c3f88da032406380c320d619946428ce704d2138c85e8c3ea0f3199466a4cc59e0e1abc3dc874f1faa19940cc846d0192030c0ab8089198a34848208ce69fab1ab43db86952149313e3328d1a989733841b7826518961136135809c8057055c04480610c2e183c1f38471081e41ec814858900563434666819b0ae602dc5f386ad0d6217243db87a70eb21cfc251851507e900ae83d9029081e11c40ab808902a6018430d860f033202dc35786b10f721e9c368873f07ea132422680f120f20254227802b006a032c1568c4f1fa941e635887a70e7e1abc3dc874f07ce11c40ab8089218641e4223877c9883331c1b78c40a1870eac834444d80c211c420783e70d621e9c39f83f50d5e1ee43a786d10d5a1edc3ac86950332183c30b8589089a025422783a3093e173483c444d881e11c41f381570112430c83c877d0ae6113466a8ca30b8e3e9a861c15701120184004801707560fbc03a8161195e06b45eb43f587ce0fc41fa83a30756406c3be507b881e11c41f381570112018430b860f20f63434666819b205216242b980b717ce1ab435885c90f6e1e9c3ac873f094614541fa50c18e7a1ee43a78446a17f31241b78cdca0f7103c238808900c2066481480b70d5a1ac43db87a70d2a1cfc85f84c9218241ec09d8075001200fc83c857318b54306044819900c202dc35787b90da20324061815702a63f546628269099a07246288c72a17f1ac43d3873f0d5e1ee436886ad0f6e1d6434a8199017e103c2388157011201841f883f50012005c03a8161027605ac24e81ad0ae6070465150bd8066052c099507b818e413630d860f067a04da693c36f08cd30fe063861b0c1e30fc627c33d027130fe0cc80c90186022401980f704d2058c0b083472099055e693907b02ae033406b80d9019e036c85b90af189e0ac47b8808f1962121c61f50bb8a56186c30782b106f6137c1a050b9816e3e5409341579a4e055c29350b79db6342a84ac153031e19dc655908386660dea840c2b12105414e76d8f711a15406e04a844e987f3d3406548818eb212720abcd27091a33ec693848719fe41ec693848b02ae22041df85011a1130f635887a70e7e2d4e20780610756406a0abcd27091633f461e88811a4e055c24684870cae19642db8c3f169e17348298b52987f103c59286170c1e16742bf4c3d9102349c24580c920f605640ae85011a120dec1bb8f7106460ccc1be8caf206a3202440cd2702ae122c61e8cfd1a4e183c24686170b1216dc4408b4e987b41ec6938157054a122c23680c9011201840ad80b70d621e9c39f86eb199607442b9904f044242046844157a0f6055c61e8ff7077e337261ecd27090e195c32c81570bfa103c245848d08da032406181530c2e183c2c48c3d04ca09ac61f815b16a215cc6948cc896a33ef45a84c3f9f3602240308c3f19e217943444f9b853e0aa46644c3d80c201c466c8cc70ae63e6a0abd06520f6349c245848d090e11b406480c30112018430b860f0b1242dc85c90bb02ae0dbc66e8cc71ee20aa484a85df1fa5055e83d8c4902ae3dc40c78c3ca177196404b8466a173338c3be8d0904ca3ef41bb82e316a142de693846d0112056c0ac90b7213a055c1b78cda82af349c245846d1886055c62050b79a4e122c2368ce319a2055e1548156a13b00f41d5809b0d4a1e9c39f909ca16b16dc56050b3890e123468c507b9a4e41ec29350b180da0abc065507b9a4e122c83d4c4f9db6313a857cedb19e542b676d90a1989e0dbc672507ba0f6036c69384870a02347a83dcd27214241ea855c411093941fe04a844f076200ac32c82af20e641fc06550a9a0d6137c63f507b9a4e41ec851c46d0a4d41ee693907b0a02423e84c8d16a0d70664044906aa0f7349c293908f054602240cc8061016e140485186ad0f6e1d6469384871a3e103c83d8cf1214f179424f50a580c2002403b50a387ce423c1518089033201842808cd1205b1df4816509d80c24272847cd27211e42862458526a11f349c84790991fad423e15581991a4e022403080b70d621e9c39f908f1fee338c84f909919c1427e7fb80610756149c2438ce5213b) (ReplayFast.packedGroup 6 0x124432b86590bfa103c7d68cad19aa33342458347187a1df45a84fad80563e6c6568665199932b60449076910f00ac064808900c202dc35687b70eb2221c61bc40f214d221e6649003039631420aac0c906f60c8c0618fad199100ae0ab802b00da0abc0aa846d08ea11ec28b80f50196176c4434517a0fe347a0aac02b055e055428b8199212a3dc482982e48a2f055401582af1fee01b40ab808902a6018432d85171faa3dc41bb837b06fa0c8c1998cad186e0a9405b86b10f4e1b0c7f580f520e6032c0478887031216dc3f48caf02de313261bcce5194a31d407a814101fa032c61b808f02de310a656c08900c215c415280b70d621e9c3618feb090a32b27f5c061196240cc6414fd58a2e055401582af1fee01b40ab8cc51faa199481c4fd59a1603d4839903f019533168598cc519f7199468d4cc59a161214683457199ca1214670451780560abc0ab857106f60c8c1998cfb1faa331428b4cfb8ae200ac157837b06660c8c0aa8ff702ae02240308fd5198a3404243848b19ca347c1528cfa998b0f9c30786190a1e13a46624fd58ae200ac157837b066605547fb8157011201846418c7520e60a946408cfb816e402c22586ae998b022407e84cd176e1774058457182aa00ac1578ff702ae02240308cc520aa02dc35787b90e9e15c43328527107533160aa802b1fee02240308cc520aa02dc67d8d0b090e343267dc6af0f721d3c0aa802b1fee055c0448cfb1076121c245900b1a3d33160aa802b055e3fdc0ab808900c2415405b86af0f721d3c332857199ba342c839900b1a11055601582af00da055c0448571198a06640cb90951ee203c41728c7b019614ac273808f012a20bc6838c491a12055484e4cc5998a00ac157837b06660c8c7b88ff71fd533162b8802b198a3f5481c8d0d2132341a81fcd271a1140e67fb81571a3614ac83f9025068e2ce42db908ea04b136c6704d1b9a36339c7838347204a34827eac08900c200ac662905b016e1abc3dc874f1fee055c3328fd4998b15c40158ff702ae0224030840f2072415405b86af0f721d3c6628cdd201641fc6844cc58d621e9c39f86af0f721d3c368802b1fee055c0448061107614ac264907f07e2331400b90669077055c0448ce71076402c69050398ae200ac7fb81570112018482a80b70d5e1ee43a7866519ba402c6848095207d4056047809508cd15c601582af1fee15c41af8f7106f6425419183331fd532b663f903319593fae044806119b60a9405b86b10f4e1b0c63c90151fd5402e1d590409e9b2f6428a8bb68ae315c47a6819905ca12346834f4d8ae200ac7fb905502ae022403080b70d5e1ee43a78f4d1fab33747ddd0611a0d3d360158ff70ae212440ab86570cb219947a68347167216dc2e485d516762cdc2fb857d1a36122c68b4f4d99ce123467045718ae2066467c457180563fdc82a81570112018405b85710d5e1ee43a78f4d1a1a122c68483ab088d3d360158ff720aa022403080b70d5e1ee436886ad0f6e1a542b8840f02ae33ec1a38163000a01da67dcff719ce122c662c6b10f4e1cfc7fb909f19c515c63328cf885cb06640cd8d0c8057186c307802b05620dec1a082e5198a0ac4240847f08f615c48398fd704b63482662c46d08e242ec66242e580560ac47a6815705ca3eec67d8cd301ea41cc0658cd10126221c2db8cc699f700ac0ab82e51f760ac47a68fd519f633fc78380f519fa032c049900b110d3f567dd82e500560ac47a681570c2e183c1f385890ae633fc43f80f501953e762e48bda85cb00ac7b88fbb1f3a063c172848719613e767dd8f9d19f6121467f4fbb80563dc47dd8fd5031e0b9484c8cac9fab3eec0158ccb1faa426467d4fd5a0560ac41bd83231faa3402815cf7119513f5604480610552055c2978bd90baa146a7ddc02b1ee23e740c78ca89f3b332c01582b106f60c8c0448061055215cc28dc51b016d0b960cd818f19650ace1508f568057055c01582b31a1603d4172846d1f3a0b4c81542e580560acc17290b71a190b9601582b31a1603d40ab808900c2066c1729029016e1abc3dc874f05a6341c0378f071a12349c06582ad20bd349e0499023110d0b4e66686170c1e0f9c2b9858910f621fc5f38b37019617241568be919ba0b4c12b8a2e85cb00ac1598d0b199a055c30b860f090a341c2c4857317ce17248378be885670acc851848108fe11ec81c8c4e85670acc015852702ae185c30780c30192121c246848b2166334c68f85890ae62f9c59b85b706ce172484b8b7117d20b8c13242b3a0f200ac159815705ca3c1c625834720222ce2625c06f089b19946928ce701ea1132172c1570c2e183c2c48c4f0ae621ec5f38b37068e19942e48ce705ca2fa2159c02b20520acc627848516a7199469242b38c2e183c1f3858920f206640448061016e1ac43d386eb0192030c0ab8573166e0d1c1b6866519ce3eec110402b88ea0acc666802b0a4e055c044848d0916341c684857307564304827444b8f721d3a159c47500560acc295902909b6112a226c093055a032a225c52b099202240cc8061016e1ac43d3873f07ea42a466743f580c2103c1fa42b3833200ac0448061091a122c81480b70d621e9c39f82b3199e2d4c66842b38112066403080b70d5e1ee43a786ad0f6e1a84245848d0192030c0ab82b3081e)) (q (ReplayFast.packedGroup 6 0x313a39dc0150556103c06d846d04a6322c2b9873b189f32342458c408e770054030836f0e7630ea625c0151883199464e4be9899a412241dc61b0c1e0cfc117482b854e331a368c0911ed605a401386d101951e76266904918d11d3e01f86f3827e01ca368c0e701e206322b7c7530d290e1600a8c9319ba02441c24517802a325c1c28ce0889b005464c8ce3070b3ebc0b44261833a06846428f551939055e030808d1fa6413a00ac1570016055c00a80d72055055e00a80db01b2145c67c8157002a036406780db04c20e141579073089a03341a38b39105e42c42439010870b11340ab801501b2033c06d826101ae03342b78c49011e114c68485b71106174424280cb059e0b5c16a8a3117da2dcc1c287310e661e7476145d1999a185c30785891a0e15cc5f3456f802a03340ab844d068e20bc41580db01b2033c13085d10196186c307856e8ba32ce430b860f090a162465a444d802a036406d844d0a2f42bc7fc444d802a033c85f9093002a033c62080db215a055c28b844d1896313a2b7c2d5067a00aa226c6170c1e0f9c2b9858910f6113228bc157002a036406780db04c2185c30784850b12313c2b98be70b9219948368c3c84c3185c3078cf31a1642841a38665167234942db85d51a3e2cdc783848b0a2e162212ec0db19fd055632d865702aa186c307833c82ab0e64015d009203d005600a848108fe11ec8518faa802b00ac0058cef02aa00ac0ab808900c23df42e88ff7205e02dc35787b90da21bcc3a78be910763eec8178f7d01120d1c59c8163002a03f412e826f0ade098433285b71a36096c68b483b97d205547be808900c233bc01585d11fee40bc05b86af0f721d3c35687b70d42055c41d8d0b201634242299089189120ee5f481551efa02240308cef005617447fb902f016e1ac43d3873f0d5e1ee43a786d102ae0d1c59c8163002e32b466986650baa20ec1fb84c90a55334e2438665107532b659c86570cb217f46564be9a0ca17460aa8f7d19de055c0448061205202dc35686af0d621edc3dc87a70dfe1b44379874f0dd62fa42e88cd31a16341c6668f071a12344c820856b074e3b746824cd382ae05548148f7d01120d1c59c8163002a0974137856f082e055c0308f9b1a2517465f481551efa02240309029016e1abc3dc874f02ae334c6858d07199a3c1c68485d11dba34141d384468ba302dc35787b90e9e15ac2e88f5a99a72fa4669909b20f1334e0aa8f7d0112018481480b70d5a1edc37f8cef02ae33ec6698f9b8baa17347ea8b3899f72fa40ab8ee90882425c67d4cd3812602dc35687b70dfe146c7ad832303924024133826b058d2fa60aa8f7d0112018481480b70d621e9c37583e717d2334c1a390271999334e30786170b12055c59c8cb58baa2cda5f4c60f0c2e0f9c2c4902902aa3df46778157011201845f48ccd19ba024c2b98be71eb607242e48c4784ce09ac3444be982ae00ac0aa8cd31efa02240309029016e2fa46638c470a4e41e2623c0c9090632d41d58cd097d3055c0aa860f0c2e0f9c2c48f7d0112018481480b70d621e9c37586ad0f6e1bfc6778c4701262fa42f18689059a09ac80482670646072410d4be98c1e185c1f3858902ae2fa2623c3e7188e15cc1b68b3699a7183c30b83e70b12195c32c8cd30bfa2fa62b983f517d13df60cc90b705c933be0158cea82ab11d4015800b092200ac32b86590bfa05540ab8cef1f5a3df47fb8feb0bca199459d8d1b068e40942954f7d9f5a33bc248802b0cae19642fe81571f4a3df40cc81971f360b927bed02919de124401586570cb217f40aa8157011201848198ccd1fd6179480180930ad61a247ad826b1ef940ce814808900c202dc35687b70dfe33bc248802b0cae19642fe81570bca2cec7eac36705993eb667784910056195c32c85fd02aa055c7d68ff71faa3fae6838cdd0bca3c1c7f54fd59fee124401586570cb217f40aa81571faa123467d4fd599c217941a38b3a9f5b33bc248802b0cae19642fe81571f4a12341728157092200ac32b86590bfa33bc7d28f0720520324061808900c23eb468485e517da1a242db826b04ca33727d6c157092200ac32b86590bfa3e9424680c901863eb41348265039209ac83c808900c202dc35887a70dd6055c7a9821b064640227d6c15502ae33ea7d2c6170c1e16248014cef805605546768cef1f4a330467a4fa58056123467a4f9b9f4a31ea0aac4910056055c30b860f0cae19641f385fd02aa0efc2c49003187a33242b983f58b922f9a0aac1551faa0fd47fb905502ae00ac24886570cb217f47d68f9a87eb124401586570cb217f40aa83e702ae022403086170c1e40a42c483f5016e06648018cec87eb0f9c30786170b12124432b86590bfa1ac43d3873f07ea13242958ff92007179461e4ff999da33d63328cf49fab149c1724155892200ac0ab86570cb205547fb83bf0bfa3e6c7ea819905ca337424585e51fd734242db8bec9fab055c01581551fee0efc24886570cb217f47cd90551f5b103c0448061016e1ab43db8759214d3e6e7fc8b39195b172459d488799ea133463b4155881e0f9c248802b02ae185c30786570cb217f42c48f9b110e066461e85e502aa33b261ecbed0baa2fa20aac061199205542b9889e910f00ac005802b1f36221c0448061016e0f9c30786170b12) (ReplayFast.packedGroup 6 0x1b0c61b8c830f3a349210fc01500c2323c6368f9301b211fc05b86b10f4e1cfc10f901b07460ec464a840d07e21324266852b1939098600a80611eaa323c7c980d908fe02dc35686b10f6e1e9c34a873f043e406c01a83a307623254021840d20e9055e01d801502ae0976130848b1899055e247909100763c1c220801502ae330c64b8ccf01b23d546284157891e00ec04a825d02d200d422781570906122c5a9425da122110400a8061191e322c211847f01b2087c80d83b1192a103461f889f0022087210fc48b189500ee00a825300763fdc28b8f550d3200ec7fb8517091e31147aa82ab04ba018410f8d171902319c671803f027e022c7b480b708da12046608d20843f00ec7fb8517091e31147aa82ab00c2023410f847b016d087e00a82531fee105c03086ad0f6e1a542db874f18b900ee12e848f002a1964814803b1eaa087c0ce819304c231bc76d8f7b08cd087e247825d205200ec6228f5518a640a4247825d00761b4423d8f83011a02440b480f7188a3d5403080b70d5a1ac43db87a70d2a1b0c1e9821f201e31cc3798c5a843f023403080b70d621e9c37586ad0f6e1bfc350826b002a094c16585c71eb6087c00381cb064a0274638828118710f4e0308c7718be0f4c664403b802a145c6478c99192e322c046847b00760674130825b18d900ee06c8093002a094c03080b70d5a1ac43db87a70d2a1bfc375803b18da0c9428d821b0b8e0724623403b81b2024c00a803b0066099c1348c5504d602f42b682c70276050c1be81c7190d00ee0378093002a0184215901900e6322401d804303ae00e41d78c94885701bc09d906a84bb123c00a825308563fdc28b8f55188a1a6428b8f5505560f9c7eb80610e8609746718c8118ce022c01f813f016e1ab43db869500ea103c2be852684bb149c1558061011a02dc35687b70d2a00541298f55090e16dc12e47438a2e02440b480f71eaa0f9c7eb801504a601843a1808d016e1ac43d386c3082e16dc0308c5d17d2339a3a1c06119c632046338d21011604fc26690b888570054632842b04c231340ab857c8857123c8148c65012205a407b80331eaa31143a185272052123c63280911eaa31140b4803301ee1d0c1f38fd700c221bc05b86b10f4e1b0c215848f205231947aa886f012205a407b8c4507ce3f5c41d88871f0609ac635486f8c32183c1f384e90c2e16240468c811a421df4266886e98d70f9c30786170b1201847a986890ae63ef41b0851a910f33c48038c77110e0234058483b98ca02447aa8c4502d200cc07b874307ce3f5c030883b2076022c8164743819209a43a14c65802a3242628cc7f18a23192629ccd11902319c628c325027e3d92626c0150a4e0982622c0d701b23ea4622483b875611dc0469091012205a407b8f5500c202dc35686af0d621edc3dc87a70d2a19d436186eb10763134215cc7318b610ac8244c4d812205a407b8f5500c2074400d803f18a60c947ab483b9eaa317463a883b198d3106809902f19b1097612e806118ba31d4672803f209520ee09f856c891f00541298061091e324c7c7809102d23e0401a8c63027e20ec04582a50b6e3424783844f1a0e11b4241848b04ba342c686840f033e3d3a41dc48f070a0ab466e473b8cca3eaa368c09102d203dc7aa801504a60184046847b0b6e331c62e8c75027e0c9409286c50f261acc05b80d7019e32947bd8c42891f123c293848f002a1b4404a844f006a1c6462046d1891e00541298c4b0ae20ab4808903a8ae3196c3684517802a410a247c01504a6032424785171fee1cec2b885b7189a345c2428d1e8e7703240638ff70e763d540618169006620ec30b860f07ce421261dcc75206a329239dc01504a6326c8398c8c8a2f0054247857d04c2032406182532052145c39d8f5502d200cc07b82690ae216dc61d8c4d9e0e41cc68c4c3b8e8609742428d168e77326c2428c968afb0324061801504a6121c2458c9b1a3e05a42db803304d2339228bc48f0192145c8398b528a2f005413090290192030c12985171eaa05a401980f704d21d0c06b80cf207616dc6578f7b1899145e23680c9018600541298c8b19323234046836f04d230ec0e480cf18a1123e06480c70186005430b860f0e76145c1308cb5055631ac7aa8169006620ec2478f072109123e7fb80150922094c247857d19d216dc6914cb5802a1cec28b8261205232d228bc0c90186005412990990916145c2db8d16996b036c23680c9018601846358f5502d200cc07b82690e8611047838ee9199e31fc632808b064a04fc7bf474388da005412980610e86022c05b86b10f4e1b0c2db8cd119020f4c633474388da0324061806100e211346638c75011a0c9405b8f950e8531ae06d846d0192030c00a825300c2325c7838c8d19323fcc1b78265011a322461d826b016e01047e5809c8e77183c39d8f5502ae031c06181690066185c1f380c9210a20ea0abc0c9018605a4019826901ee3d5400a825318d6122c0ab8699833a320420bc5b718e9055e155801504a6055c6278573082d0f4e192869882af036c23680c9018601840ab8cd1089a32041e98c6698d73d5406480c302d200cc13480f701b619946354cad8a2a2ed2635c01504c20aac0308ce719aa321463583d381160744192813f07a5313e2b98cc68e770054129873b1fee)))) (q (q (q (ReplayFast.packedGroup 6 0x315c06f8c6884b70c94665416580c60194639415582a6094c00a8c23185e307c03282a7011a064c23d85b7184a3e0c7f9836f04d6308460b80d1008e056a095cc9119f204ac7fb865b0c36183c32b8659077e0f4c1a38155047608cc1cc828d19fa0b5467b825b067e059212dc6570cb23b6c300860f0c2e096c2bf8cff1a522d4216ac34719d6340428189f704da32ea0aac3bf02563fdc00a8c27185e195c32c82d51db617f40aa43d3a0ca04aa1dfd04502550e8e00a8c34825704ac648438580aa10ba095ccf9025633f20b2c34702c9055600a8c2518620d1c2db8f5c825704ac2808154843b019410e42e58d6602da169c46f1dd9098623780b701c2037c653421f81a23f320b2c5b7107d04ae6488015007604ac04982ad04d200a41b78165044203d424280ca82cb04ac04982ad04d200a41b78659070a41a40958093055a09a40148ff306de09941358089033205943078243043e186c1a282e504c20b4a172c60f0c2e162466b850119be2bc20b2cfd71f82059417282d4843f04ac04982ad04d200a41b78659043e0e1623382e581ea121c065421f8256024c1568269043e0b5600a866518650b4e16d802a84ab006c82c86a484431964233421f806600a430d860f067a05340984165802a308c6188c21182e0a9c02380d502b73ffc04e412b8c2e183c09590430332065c1728d09199a337463d825b0b6e162468385d10ae6056c5a7412b802a0594821821f04aa00ec30d860f068a055c1a3838519a2320403281d101fa0c9456086650baa3484110848d0a561bbc26487730d8e04aa130c50320ba0c9466a4255802a00ec30786170b12087c821861b02ca0d141a3825519a232043be8325157d095610f90430c36183c0b2834504a909764b2836b12f109561a390b50c1e185c2c48ccb064a31fc20b908a843f410c30d860f02ca0d140ab8015184a33746718cc718ea019407e8325043e40ec246852b099204ac36287930dda08f465b81cb0435087e30b860f19c21624627850115e1059666d904304c2087c12a816509c609720b2ccdb2086087c12a825b07ce0984076806b05a6342465590571a4e16dc06582d5084a3ee40b289b502de312216acd0d1956342c2978bd885a7096c1f39043070a1cea161c2d50195095613080ed04aa342468382d30a060b0c68642558c1e185c2c480ed00d60d1c12a8cd11a2e15cc5a8883d05ae032a12ac2550587137c2954255868e16dc332908c843f336c130821f04ba138c1308149017e071c12182e919fa183c30b85891a1e0d1c2db8842843f336c23681571f260b0c12d84871f82087c6688d1704aa345210fc60f0c2e3e4c66d82610586096c2c48fc1090e11b405f8157070a3334683821f075615cc05b85b70d6217445a787a702b21cfc4e483f308123ee21c2c347206d0b0e16183e7070a0e8c68685011a350e8e2818cc50cca32ac29785b717b10b0e1618385a0d23422161c2c31a1a0d1c2db908c8587140c33285b70ba1098600a86170c1e308c6158c2f068e16dc59c8c1d04b616248458c2c84bb0524035904c84ab347c06f8cae843f342c06f8caa82cb03b47dc82cf1fb5055e0ab82a3054233320abc82b19b900ee61582431a1d005601d816502ae0adc1bb837b06fa0c8c1998015043e3dc433b8255091615c200ac15700760efc01d8157056e0dec1998ff71ee2059400a82530bbe16dc7a44255812205a407b8f6b02d63d540b28255206a067c659425598de065464241658076055c1df803b02ca09540ab82b706f60ccc191837706fa3fdc04a8f7118ca3dac0b4826102d603dc1528c3a84ab00ec06b80db04ba4204622415782ae087e005803a82cb00ec00a8253043e3fdc15b837706f60df4191833302ca408412e80911ed605a4622816b01ee3dc42db8c3a82cb00ec10f82b706f60ccc7fb82c3077e145c048816901ee3dac0b5803b06f60c8c1bb837d002a094c038865b1ee205947f08c3b031a096412a80ad11890b0e01d821f056e0ddc03680610cb6195c63280911ed605a407b8261074206fc065846d058602dc045808d08990b0e01d82b706f60c8c03086b10f4e1b0c1618fef02490b0e00a8c9e84c302440b480f71ed605ac01d82b706f60ccc191837706fa3fdc03680611ee215c40b28c3b017e11b40458f6d016e315c01f8f68843f00ec30d860f043e09747aa8c450682401212ec0d901ae00ec00a8fdf190d087e01d821f155e3d54161803a843f055c00a8c8f1932322c10f847908de327476d8c9a843f005464c808d007631f428b41578076005430d860f05620dec555834080770054030848f0076324c6768f8f01223d540b48c45006600d407b81571a123c1c2278d07019211b4241848b070a09a482a8d0d0116067c1d180b682af005401d825302ae33347fb902282af023400a803b1f1e324c631813f1ed605ac2478c451f0215b434b87b90d46055c0c88cab1ef6026c6244157891e00ec67680151f1e324c048816918c604fc622856d0d2a1edc35f86ad0536023407b8061016e049c2368479099214ac686403b891e005401d815700da3fdc620825d1e0e02542208015043e325c0b48035089e122c39d421f812a0184130821f02d2311401a80f7089e11b4241848b19ea0e8c05b808b010e31d46738c431ef6405a1d1c0610d5a1ac43db87a70eb2) (ReplayFast.packedGroup 6 0x22c6104c2385b60e62610c5390b710d4617d836d06a1307e15a837a983b023423d86c69837023c07280ca98330ebc20e83fe982f32fc80d4b53982e065c5a94c17982e370c0cf8e14982f06740cc81a11b8d2fa607981c496a7066c0cc8dea96a31d1c39e4aab87e615bc03b49799f1a1a824b2c043081a0fcc44fc56f00e922762e28468910f041c0b3478d833a0c9409244e7875e139c3c6486f81aa012404e48558d2a01da421c0ad031120fe2a5862287770eec1dc8622872b0d6c18c4393872a0e4c331483d890a100241dc421080920ae0e590191ec2086a3dfc30106311eee20f84008f7311cc36347b7807a10443d7c73100e91e9e7c68f6e8f4b1a8404d45f580d6032a2f6c5f50bda198a3cfc0cf007a01ca3cec5f309611e6e2de86628f2b0e941f84793826600d41ff478f807a05bc203467b8cf606da3c6c48d07fd1e1e01d81608f031cc4039477f85ea0d223bec48507fd1de618887090e5a0e022e8c1271df617422f7c5e901ca12c22f4c5ef0bd2198a3bbc0bd06ed1dce34a83968edf1b1c7b7476d86460dca3b4cef504291d9e33980768ec309ac057875f82d6045a1d4c3a90aa10a3e1d283f285170a3c330828a8eaf015c07282890e9f060c057474d8066040c18d82148e970df41b947498ce601ea3a1c67300e51cfe0c7816d007e101a39dc03f073f0e7c03947378d7a045a211c08b04da073421143b59ec601ca1d9c3b50766188a399c19b0d8d1c56069804704e61c52398c6970e531d1c04d472582660d0e322833c86770cec30a8342801b023400644238532108a38ac0871f45056e043815a8e1f01947ad46938c5a1a4a37ec067113d1bee0c88f8a8def022c7f446f381b642aa378c4731f4d1bbe14e900c84b7064412d46ed8322411a375c08720f91b96150889c80ef018403b407380c201ca03cc06100f101d603080748437019410d409d810e027204fc087013d097e045825e82c302240b041638112058a1f9c06707e5026604380988893023422443f180ce0fc21fbc06707ed049e03181268253018c094412580c60492223c08d088d026e043809a8d9b1ebc36646e18f5e1d9a36dc7af0e291b563d7877e8da31eec37d46cf8f761b6a2bec7a70af91af63d386bc8d8f1edc818456d8f6e15b2362c7b70f1d1b0e3db874c8d7f1ccc39846bb8e661c9235ac7330e1d1ace39986fc8d631de43bb46af8ef21db2356c7790ed11a8e3bc874a8d331e6c3c646858f361e1a341c79b0e911a063cd87808bbf1efc2ef467d8e521d8233cc7730f2919de3c986e08ae31ee42b846758f721cda338c7b90dc918363d2860c8bbf1e7c306450d8ede143200dc6850035174633e801a8afb19e400d45718cea006a2b6c6710035101e06b8061080d0ace03282b28a57024c787451b81263c2228bc06f1db1123e0798ee4845f01b41174269812609a2131c09304c50996049826484cf024c133440180de1002098c06b026104de0358136827301ac09c408580d20212057c08f015d04d60358134826701ac09941678122059a201c06f08051016037840487ff01bc1ff444f876e3bca226c0551dd511160368ebe802b00546194443802a30b2217c015183d10ae00a8c2a88471bc412f43cd81ba03ec0a1816d007e0f3220bc5c10cc5101e7f8807287a719bc33143cd8ada0e7e34b87b90d76045a1cbc0d90ad90dbe1aa828c85ab05ac0e042d386b209862e2828c84430d541cc41a780de101a0b4c6f70da905961cf865f072d055e28a8a1c82571ca43ab40b78952118a01dc7b70d9d00ae67e8cf9025600ec01582d3012205a40108f7b044100ae67c812b0076055404681530c36183c7aa833f04a6195c32d83990056110c05b8ff7046631040ab8c4119d632a40ce806301ba0dfc7c88f5282af02347aa8c6f18ee0dbc1bf82d4816f04ac30d860f1eaa0cfc32b803b0cb60e640aa80b704823d540a982532122055c0b2802b0886069c03480910cb6186c30b86591ed605a401980f7031a0c6c07180ad042a158c22e83d9010a04ec63c819d024a3e5413043bf810e034c1398047013102de32b865b073a3d5430d860f068a02340a982530056110c2228f5502ca42441b7809102d203dc05b8ca31942315c19281cb0096086c1cdc01b1fb21bba05bcf6b02d606748488f5502ca0e6c06e837f016e3d4c356826b0f6e3e0c36e81b5027a31641368c5c873705946648c5f1972401c0e58f6704b50dbe7aa8c6f18ee31c40c980dd06fe3d4c135826d1f0631d2169c08d1ed605ac7bd8f55002a309c60d8683182e306414e8063033a01141b780990d461ee435782d3016e30c423c8edb18650dbe00a826b04de3e0c61242d59fee105c42a4261811a098405b8cf301ba32c212dc0f9027a049201dc015007608dc614403b825600ec048816900423dec0aa82219de208820abc25b18f1055600a8c288077005401d812b0122196c0aa836f055a09a40198fc482ab04ac0aa823d01da055c32d86191ed6063422e84c6834f024432d8fd082af196c32b839b02563d5430d860f068a055c67e86170c36079c01580691eaa05940a98253012219640468443088a336c63c819d04b6119c2318051199607447ab86ef0ee61ad4340875f05aa04ec0428409079a00e407b801b034e315c0258ca0834f069c67f42d58d6a1b1c05b812501f2)) (q (ReplayFast.packedGroup 6 0x1ac0378de101f201a46a7803f027e01b472b80bb003a3a0414d8761059535de034806f1a9e00fc014809b0dd605ac0bb826b1c4e146c33c8e6904de3a026bac06900de353c01f806b1bc204fc0394d7182ee31da1cfc16b073d35be6b78dfd02e635da6b7c17702da35c26aec53919b918163058605099d34a63e784fa9a4b33743274c4b88221f3c3f0864f0fb31eac76787d88fbf12ec62547d98976131c1f087d90aa214e43ef4ceb8b8a02b42354caf839633aa00dc40f00d2006c6ab4c8f86ce3cea452c3ab088d226e0cb8c8e8feb1c241884493995e193a1d6c1f10ab1006e205840f0926126405d806d00d601a402f8027003a05546a18d351a9a34cc6938d25003619b415485bd0cc60d541ab80af02ce34c469b804502e6026c0cb8ffe8037103c20580691a9a349c692806b1a6a34cc07c8493092e10243e7805f114a193c1f087ab0b62226c767856b0fea13ec26485510ab2073c1d6804b00361b5c1fb47f580d601a40a881bd0a161fd2692c0691aaa124c24c8d1f00da01a46a182a900d201ac69a8d3301f202ec69484c909de34940e381911a7134a6063852898ef31dc04d4d2780d2021c0468d3108ae3542692cc6f0f9613bc3e34d2380d201ac69a8197032234dc69c817f1dcd348668a8d4e904f209c4104d1f817604ec0e38d0695571c2c17f401980d2355a003c019000e2aaa68dc5bb0ac534660348d4c9a0f01ac0348d068f9f166406384ed09e614a43e788630a0e217a3e7c7cf00d2103c6aa4d179bc204fc6da4827892e209a68ac40f08223a62689c6950ea60fc2687c63f198d34362078ea49a17170c331477985e61de24b2c3a512c91ad635a8c5699ef0d7c1a24599818e33dc2cc4d079a0a341c699806b00d2342609e8d349a0f01ac68280691a71341668281410286364a682cd9b027e372263ccc7902c11f7609f8de48b3301a400a84f30b3204ec06380bb00d63abc2588cf90cd2198c67d87dd1bce33f60a08e2c99f702ec0e38357038133e606380bb0b7a12c267ac0bb038e07041ab80c70bd212c23eec0691aa91f366aa8de7027e36ea2ccc4ed018e01b42948e5d0b32031c294806f0ae63a922ccc7cd018e02ec27b87dd0b26166425884ed0a523aba3e8c4b11d5d1f3627b87cc8f9f01bc75247cd818e031467a87cd0fa2331c31e852906f63a541b687ce8fa31f3406380c50fa20de41b58e9519ef13b42944cf5818a01b4035833b0c7e331c1bb4cf386d63cb41c08cf18d7e1f1262cc01d005217042e282148e2f0d7462c46ad8d5a1c5a677c5410b0933b634d8741081e0fc4004807499d70a6c38746fd8dfa08720ccc19703323ca2674c61d0c42079a673c4e3029a04ca672c1cb19c70aa410e4767893a1d9c3ae405180a2038c0424739888e0f1c39c875088033bdc2004755856e420a33cc0f1071a07122ffc4490bc219e43aa45fb8bf619742ff4ce1836630ae615864e982f305c2334cdf80d604cc01680ca99bb1eac66dcecf0aa1336625d86450c45335e29c85508b1f15042c74cd5860a0c7a669c35d0b8a02b41484cd186d60e0a667cd431caa103472b4ccd9c9616dc72c4cc98c76331e3358654998b14e42a986b58d6a1e12660ccc10fe5330e04780930b8608441494cc1811e024c16d8203051520be10183208fe71fcc41b8507105d32fe7388d8b04de3a1a2c7c58f0ac532e61398d7c8f1f063c3c74cb58c7619523fec50910e91fce3fe8cb50fe6142465c88748fe71fa404a809301221fcc12b8e050a0239aa65cc50b196a32de28387e8996b023c0488357031532ce17486009963082c2b248019b3636540b78d5a8ffb1ff42838800995f1eac38482fe9957154c654c6810e19329e17981130625329604780910315328e3d587091f61328629c8552929318e44a4481b86da0d9c40d4c99811e024464bcc9719311a463168690992f325c6ce81731ae9327e78d87c2993332646fd46918652193434887b4993b12c42334c9b811e02440c44139805a04c427781388d9b1b343e14c5586aa315264ccd9702ee35ba64bc16d02de357264ac513105d181e3018607099d07960f181e50c45324e04582991f85324603281cb0ad91eee1d787ba991f03f46374c8d811a11e43634c8b81e2032a1b9c38d06e532266c580451b79321e0298084990b14e47694c838ab23206768864a98ff1a343d84c7d98563b1a63dc5370a7a2c1244fc89f07e131e67c286a7013531960238c6498ef1cdc35247438e861a9204ccfed01312fa6067803d17d205ac04d4c7581260ad40654c73820e1c62638c5710d2d31be03190b898db016c01c4c6b81d6053c0424c698a8e190c3114c67874e0e947454c6584e602747d082ca98c717941664c5f89b63176246840498a312246284c5b86020d6c18d42ed85da1cba3dec36d0f793166056818c98af14dc2a94c5585b60e82448c66b0cc521f6448887c98a719a43cd4c51876e100235ac6b50621313e3d58f2e8a0b14642824c4d86ce0d32625c3e1098d3126322833e988f19b417485f8988b082c1904c4385e60dac1944c4186a6198a61fc301063930ee1a9831a98730f842b34c378cc2197c2fb4c358cda0ba41d04c33856a0dda618c6750eb530be3368662985b15142a180389123141c4484c2b9fba0e0a13bc2c104ed30a617a834e984f075c1314c25811a) (ReplayFast.packedGroup 6 0x17c01486970e8e04646ba8e5f1bd23ac407c845108ba3ab46c583ab013a3bb413582631ce1046634b8281072e04642ff8181081e1d1c01f802708ae361c04d816b02e6059c70741198bfe0604207806b1bca03e40368e5b0d2e3d7c34a803f00be3aa404683ab19223bb47228e6d022e04640b5830d1de63164233439785020e5c34b87470d2a1b142ff803f0302102406380c5017601b4035802908ba16646e88d67096211442f185f3013a378c6ec847f0ae60a7c2f085b704d6098c6eb459988121a5c7af806902aa031c05d84b10be617a42ff80f9007e01b4034801d00520f8408b811902d60c3477383550a370854122439f9d5616dc7374397873e01a42ff806b02a21f1c34a8f8d0d2e0604207803f00da017c7158de51cb6096c0c880f9024e0fa41f583970ae10e7e03485ff00d6054420486970e8e0604207840d007e117428d839f0a1e16643f087d909f5146e6e48eeb1acd0e7e03485ff00d605443e386951f1a060407c839f1c5a110e0cf84cd024d0e7e2ff80f90d2a3e3434b803f030201b402f86ed04b606441f484cd07d615c472e839784321b1a140c181081a01b472a840f1d361a7438286951ef2102406380c5017600a425885e30be639fc2b9829f0596201413582631ccd06062ff8409018e02ec037806d00d601a42218d97007e060472b8de1027e0a0468a8d751d4612c42f185f31d020a7c06c83970d2e1a743a38705059a0df40e2816b0bd2026c0c18d82850301bc7538d9700de10242ff803f030201ac6f0813f0df63a8c06d80f900da395c034805f005219e4752819f08e61d0c1cf8e8105360e5c34a86c70116021c7348d83048a0a0428d439f9b2e17fc035806f1bc204fc07c8409007e060437d8ea301b619e4752819f08e61d0c05d838d073e07123a1c06b00de37840368e5700be0cec74882a7064a1f247bf473b9fba193a33ccd970bfe01ac0378de1027e102401f81810df63a8c28786790faa031c27785288df701bc06380bb08ba12c46c185e30be6033c0398e81053e1a5c34e87470e0a0b341be8be88cf7067c09243cd85820e1a0c0c06f1c4e19ec6cb80d70bfe00fc037806b03023c3c1e68de0880f064420341818cf606046cb85ff00d601bc6f880f90286035c39d467b804e05ac2ff816702da01bc70643cd832219ea144c62b036b1d8c267418180de01ac0c081911bc106066cb85ff0812031c05d84b1030206d4144806f00d2110c2f485ed028600fc6c88e8d1dd63fb41cb4289818e02ec20484b108a601bc03484430bd217b4154814301ae01bc02f8eb71d1a30743b941b5818e02ec20484b100de01a4221806d0bd2398a0c0c409018e02ec2588d970bfe01bc0368181036a395c2f985e30286035c01f80c500de01ac02f80730d2a1a5c34e8f8d0e8e1c147758d691b02096c377829b059a0c8c3a58d8c836b06046cb85ff0286035c01f806f1b221d0c7754181818e02ec20484b11b2e17fc0a180d7007e01bc062806b003a00a422e84531b8a01cc34a86970d361a747af86770e0a06d40c08289015e0d6c13182150b460f346f680f9022d0f3601f806f00da01ac02f8e631bea3adc73b80f91e11060606b806f018a017c014818105be17cc13186fb0552307475b41818bc6035c01f806f00da017c3b681811cc20a7c60e418181ae031405d801d00520a6c165826b015e060413183cc8edb01bc745808d18cd0f361be814301ae01bc1bf829b05961db41e68dfe8edb0a6c062806f04da20ac3b68e728df701bc036806b1ba639847268e39011a0a9423d86fa98cf01bc036806b1ca2376c7448e3f01f2319c6484dc5817605ac00e80af02da050c06b803f00de01b4035805f004e0a0c14481671c3237fc7038e171c0637141d3901901f23bb434b4f0f8a5e19e2784c3a71dd93bae0bb8eea9de702ec00e8281015d3bb604581d10ae13bae068809a9dd31af43694ee5804e05fc0b34d71808a03446b84edb87c2158c76cc61d098d3afe27d8e998976131a735c1671a6d385614d82a11a8937f676b84c68cf7050433d80729bf715042b146878d0e12823e5c2571d8117fe6fe806902aa10242ff80c7017601bc036806b1a6636d46c98da708fa067c2668dbd1bf6366c2588cf50be604ec27787cb1b5d37ee0368da700d6364c0348d33018e02ec02f81a3028205443e38dfb0f3a36ba6fec06f00d236766998d9d1b691f2e23e805f033e13343e58dfb81b20a6c3638c6f0d2a0014039470f83a21c3a6f5c1f1062a370e6548558939718b44e58f1e9b6f38ac2078e269b2f01bc0348d4e8bff17fc0378db48bff36f46cb85ff0812367406380bb00da12c46d385730b2e223a6cec40f1b71365e0348d329afb19242ef87a88bff01a42ff8d32801f1d047e48efb1f9e003c09347e18c9e1f826bbc5410ac9087e044821e8fef142c3fb458799f630bc0e345838b0e18442c145ff8cf2102406380c5017601bc03680291b7236d46d384b1081a178c6d984511b6e11dc1d582a90ae617fc2db82691b5535d674f840d1d4d312e7518761881a3a6a3afc5e90bda093233cc06f003636d4037801b00d2353c0358de100da395c24c8497027e00fc07c8d750d2a1a5c34e8f8d0e8e3d7c382878d1d2235dc6c18761189605443af86789897006c034806f1a9e01ac6f0813f08121f3c62584fa8ec3))) (q (q (ReplayFast.packedGroup 6 0x35f26f6c2e90bf5378e17986370bbd180617586009bb70ba41cc4dd783e2348e6918ec69b2319a46c8428185d20a026e9c1a3070d37160d781ab11b5365e25485950bed364631f8f309b1b07c46c0c2f3062135a61798d6897f70dac5fd4d75877a152a6b4c1e9062134a624185fc9a4f00644314d2385e63cda68fc4830961347617f831305e62af268cc1af035624aa402c3551009341e80d848308d51a7604a869d00711e363c68990917b06bc45e4cfb8a2a2eca67cc1ab19b933d61f184c699db0d544484ce386c231f266ec36b18f9330e019803504d2032480d4c9382a630a2633cff50c99318e0a9818a98b314f43148d7c98973c843bf4c3186ce3cbc78e877e8b1f0f642c74c2f8202059a60ec0f309612fee3858f1e8f171e2c3d6c7ad0c9d2fa62c68dfa975717242ea8baa97a717242ea8bfa8e771cec1c34ba98a322efa415c4a50501209e6148f211f61201616d82948fc310d45d647dd8b221592255c05b08d50f6e25583db08d51f6629c87a08f9f36c43328dba8f930b8c14047c78b4615923dec3671a391ede10385688f4b189c769479d9ee60a523c6c1ad120d1dce24b85e68edb06cc45542dd85ba0a523b3c0db0ecd1d8e31987bc8ebf036c676475781c2318a023c04717a51d3e06a809a8a0b12d4282474b81aa1eda39fc1430e7d1bde15186f68de3037c37846ef81ba1bba13dc46f04f5060607381808e87011477546fd8202339a37dc36b1e591bae06786ea8df30d6466146c580ae085234ec3b1098d19e62ff8838800f15cc00346718b5a10fa2ffc089011630a22f8c48d09b630622f7c0e50e9d17ae32183410bc3187c2c245998bce31fc32745878c420d02295c1a30a65001e00386fc88ab19143218402886b17342e48ba8813300f404c43c7829a10e4028439783960a9c10d43318c460ecc172c54900710a1e1d7877c850319b42fe427b874e111a12dc0ef087602120eec1dd0a550266067809900e50426084871884ab0254035833906623d0c31183bd007107560ea822e843319c4374418184fa049602c80ae82330f1c618849c818f015421a8084817718a429b8cdd0c95017e2b98ce280531ba410d402783220374637401d9fca1be4649401b853e1b1a00cc5ff0036341c09d806902aa0604204806b003234d420780270fb900662ff801b027e0064034801b1a0e04ec0aa8181081234646ab840b19ea354a00cc01b1a3e01b4034801b0bfe04fc6a1840902aa04ec68380271aa600646a081cb0232006c2ff813f1a4e03e4683813b030202ec034805f038205ac00e846108aa34c46a880d501360eac12a4027818e02ec67c85870961006600d8d1f003617fc09f801900d2009c69880d5030204640368d4301f20314014837d003a171422a82631aa208fc6a38e15075609ec6a4826f0e020b1a00ec0690036341c09d815519f630bc0368069003617fc09f8d431a0e04ec0aa806b19f6198c1c8801c804f01b4034801b0bfe04fc6a18d070276055405d806b004d04660368069003617fc09f8d431a0e04ec0aa80bb00d60114026804b1a6235346a080278eae117423086631aa6071c1c8866d003b0cec6a58325104d006e0c085ff00d601a400e8d3501f204646a9840b08e200646a6801b033e133412d8d49024a01a400e85ff00d634d407c81191aa60604238840b1a9a006c0cf84cd04b6352410c86c11ebe009c034806b1a6a03e40368d430176045c0b581c503820e34277833b1a960c9440e425b80d201ac69a806d1a860a6c0708d2718dd006e00e8069030204646a9806d00d6006c3e7889504b6208419d835f1e81096e3e7889500d201ac69a806d1a860c947a04219803a01a40c081191aa617fc0358d3501f201b46a1878d0886006c3e78f411129009e00e80690232354c00c818108e217fc0358d3501f201b46a180c500be054469c87c70322037c78780271f2e1e3412d81271a960c8c1f4821905ca19dc3a581b884331f1c034806b1a6a03e40368d4300be0a6c10c8d490afa0496025823f1a81009e034806b1a6a064401386df036e05ac0b68e6a8233007408c82810d921b5c0c080691a9a0e940358d3500da350c063847f0ae604941fb4281830201a408c801d1aae1024143847f018e02ec25885f31a9201b46a182a900d634d42ff80f90f1a352c6a6804d02aa017c1408d31010e034c2f4838b1a460714363816b0f490a1e034801d030217fc0358d3501f210240a88d390322049c26484cd1a510a0606385ef03060e2c77341198bfe01a4035801d1a6a03e40368d4302aa060420480c70176017c22e8d31008a11446a88477075612c408c8d3904f61b0414081971a6e3b943af427b810e01b40348d43018a017c01487470ae23bb40e58d471a82098c135827b013a034c6a44281803a01a42ff806b1a6a060407c80c7024e049626484cd0a52355208cc045010e03e40c88eeb01a21a943508f970afa1b1c10c8124803b0604037840f0232033c00e8d751d6211746c5401d823203640678181081e103400e8e831cfe11746bf401d8812031c05d879d0232035c0678181081e01a40aa80bb00de00746c38db7050217ac2f88663050e1d3a140c06f0302103c6258119019e361c06b8db700d2055406280bb08c20e4c17780ad1dcd04662ff803f00e6060420785ff007e0314037806d00d6) (ReplayFast.packedGroup 6 0x18c464f8fb2909b33c46db44d181f212e426845739bce33f46aa406d8ae63a4200cc0c500de01b442685830a0e00642ce885e909b141c43d85d5110520ce0de815090430bd41a5481587ae131a24dc49b10a91f56336879a818b006443180c509d621a22f5cc7f0c950316062888f19222084037806d0032218c2ce85ea818b410406287d5104103160628d27112a18ac036806b00d2093419d82bb06be2054345884c902b01b403480c5049a0ba42e68892818b32444108d27112a18ac00c864b10c61eac2d38ecf111a315c0f480c510662052823c2f50bbd0316062806d00d60c0419d8f0506ed20ce69388950c961eac76785370aa20f043d48833208b0bd476985de992341043eac1210faa006427a88628bd701ac2f548558082324442a50438862131a820c01910c601ac820888f0b3a37a2820d04100de01ac2b98de0a08301b40358dd098e331c403b4d2789e6349a81fc4cd000940ee17d8361064d40e62df866d05c617e281bc5c31db2159a1cdc1e504d10e5e0e5839b072d1d7e238875e8eaf0a7c3ab489f827a227a810c59720412276056889c9f230d6c19043f98b3a0fe2659c5ad196530e62e08c38808f034c0234f7f80c63dfa0ccc18f0331003e031800e913f06447f946ed8822010c03a400582821d7c2078efb0dda005c002889e9137022444d42e185c20b4406542d985b23e4433085fca06b0d74766503383d215623e3c5bb0f8d40c617a902f82263ce2658c541196140b62898f2ca05716ec2d18edaa053023c04a8468a04f04bc1a04ba58a0e2e92812c12d0681408e17a83670e15408616b85faa03f190c7a250198446079a80bcf770d2d23961b388e49faf0f947eb5013817a071a7e9c3090e3139867308fd317b931a61808c6884eb095c13a4d099a0a34e46848d32a0230f84235434d84a2054c1a6500f84da0e02806c3d5097a131a805c26d0efd40263bb81c69c77197c0c64cb99cca32e471d4e9d9d1e199474e500786d60d9c4f042ad855a0992801c25706911d3e024874e9ff3075c1334ff5820204c27f9c0f9024d3fc617182949fdf0ad41344ab19562277a7f5d01b00553fa609983408e171c2c1884c438c66310a6dbc36707051c96392833a989736dc69c483d907a17ea56bc25718952b165628ad69fc30d9c55a4fdf807e01d27eec3411fb704143114ab194da095c55844d589aa137477a4fd986060c1401c4fd786b60f5466a4b1d860e2c727eac4e509b2188a58ec30900712b5e58e836d15ad3f4e28a8bba99ab335418f83030071130e32284c30612188a7e8c0ad08cd2ade1b3836b156d3f361b38348922b245448f8519122d2b161b5836715893f2e36d87c29f8318fc7e04f958c4e3e527e2c0bf038d3f06184833c98973ec41b38c4a9947328c7974dc39b860c427decad3121604845b54e7383e239ca7ddc2511f75026613980988d0f17943434fbb888216e27dcc0bd06f13ebe230818a9f5b088c1a04fab875e100a7d4c24d190e091a67bc63119ed3e8e28c8fa29f4f190c2c043199efa0c627d2c36b07013e8e25a8f109f430f0405d4f9b850a12827cac6310c662baa7c9c44b0eb53e4633682d907413e3e320862305cb151c17240b78b7a0f5c05b4f578a923d5a7c5c4bd1f0139a6734803899ef3c6476584b50a321344333811d19ed1b8e33e86e2996716f42548cb29bb719b46ed47ad9f661eb43e14f8385823b0c29883869f030f442634f7d83f2082401c43f98c8608ac2a383f90b093dee15b8582898313046344f79850a1272768ced10c9d007614c801c9afb18b46be4ed19da232822c9c63b0b26331a7b9c36b15d93dc6054818c9ec707c47b14f6f82a6061a7b6c5ab198d3d3e1608f4e9ed3144c28a8bb882af144c0ab4f238df63c8c6c0455783e2155a48ac5130a2a24527b3c1f119893d962838a728d971c243654f6385e61ad27b0c3bb034d3d760d988c69e2712d42888f129eb716946634f57844a16127a9c1cd0afa1bd47f24f4f83660e1a7a4c2f30c5a0c9a64ec08f012a02e40618c9c9e77406c2334f37895a119a494c50712513cc6099833a9e5318b43158a529e4314542898a84993702e40e38c9a9e3702fc2914f0f892e3b0a784c187031603940e34d079a0e11a2779c0e909613bb615682629dd718ac3168ae29dcf068c0b24ee58c8608ac2a085910b013b4e25984c6997b0bcc65e458f8b82163a75bc2330b053ab62e08eab87c22fa274dc59b0ca93a362cd8cc89d173d4421f4e8982260c5273fc1f11cef189c7394779858207c43bc4e739e5e3b4c3d586090fe926d6739850b136939ce5ec8509137d2a862838c00952f2a5c2838aa09cdb142c4ba4a2f83e228ba67dc51319f539ae1b58fb297f7044c0d58bfa9cd3190c2a486229cc72f942838bf89cc314642898bc49ca339445ee850913853946283850b1371393605483e308d538fe5498507153938e671c895d0a122a4271cc50712b7142c4ad4e1995f2141c577498d931a141c4c746d58a322ef22abc6d51c2a155a70bc54503f615922b1c5bb0a82162c2b14e158782131a703c9550a1629d2657c0dd195d380e1b58ec719ba1ea42968ecb1e5937fe0d78cd09bf7016c2634cb38cda32ca3e4c5bf0f911a2e345864a9beb0dac3bc4c819902335a6e9c2bb1ba537c62d48dec936b141c4da4d7d85e6)) (q (ReplayFast.packedGroup 6 0x127a508c9e7145241e4508506783e2154e767870920ce154a870c3671e5e3d043da852d0d7e36da86fc3671f65061608481849c8338dc72083251b9d437626f8c7e800b11c400244078282101a6eac4df026d34fe3348d3e9b870bd46e143d987b241424fec62913f915d631a86070ae9372e04b8d611b9609cc6ea50db812e09bc65c50b387760ffa734c59b2081344e85984711a2531e605c81c498d30c046348e6884230d641088cd48d97044c0a286cb1e3d2b2655b8ac882df0124068816f18f143660d58c2aa1af0d740c350d58c9e051434787b2982f198460b50d3812a122c06550d18cba19841cc50cf867e2052866cde51b7204fc6a950cb976a14545eb50c99ed22f6a488c5070a120b4a487c90f0a0e2442863c3df00b90cfe3098621067d431663f84fb0c7e0cfa861c2390731284e50a850714254306043829904de1a22387c2a10e1d42fe31390bd898e0f04640502f85e640ba557caaf06ed42ee06e868882d30d247a5825f02d2058285cc36d05f6048434850b184ae0d22216c42d098d1fde3fb80c49fa317147e84f858c3e184419e47dd8b86081c3ee48f781ba42c2472c8e506d60db447b471582ee1c5236cc0f9064a0e5a004c47301aa140c0b086d91f0a04ac35384470012026a3dcc0df0f7113961a98f3489b313642728f42a07f035c81f50b78eba127285ac04308224262859c40f213142c614f8fce851f11c4205828e85b319b416c50af829604ca856cefb0d3601e210dc32504353fee0ca8ffaa15711d41558fcea153052c404400f801e0fc2852c0250109428e2058794a1431084227509f81b621a284ec46f074e11227edc1031fb53fee2398ffa85971794165509b83260a743634517876e145a636c3b318d9426606d8076a12f05341c2470f81161c3a6fcc5bf05be0c4a400cdf910012c6656284e101762afe55f8acf06da2c5a55fc36b06ce2af2270cb1906d60d9c55f44d789c2135c3114dcd83aa093a6b2cacd06da2c526b0cd6104e209b46b24d619ac209bc6e650958772131a849c0f91efd4246637800f211f005c1f848e591ca239a846ca5713d607c457c508b86ce0dac55d4fe186d63f82844c367105142160f88ad6a10708ac1264cb18b8232c2840c5c121013c767638f1d1d811ff628587fca1030f848144da3803e00bc6d1507f86b6329283ec8790a121fba6cccd990df5368e16f82149b2f16f46cb4d6f8cbe326a6afc27104de368a69fc2df0bf134be71181411bb934b609f8db09a5735bc6af4cb79a5a32dc695826d1a5d32de13782711a7d178630a85e08fd732dc3f5507b81820dda6a2c16f036d34f63218d3c98470d546114d3d8456161430f833c9a5b34b469e82731a8941e62d79040a0ef00dc01a830aa0eb080c7c8507387c23b6461c50718c563202836d06d166641be285897ea0db14242838980931b2634285850916d907fe2a281ff18710c4e1ac82030519044617c8111062541ae7f686eaa0d303ac64347f581f2067c09345559d9e1fd43048554825303e409441d38396074c18850678c120c422b7c0790ade20ca832c6970e8e1d0a831c19d1fe51bb606d86eca0c30dac446505f85ae089c126505d81ce06321a7c2f504ae0d3a82bc53920ae192a82dc4db089d41661e08ed2a0af1ea482acc81078241127a3c5910a8217047a34565840e170c2b2504f81d60702820c63f0ca934ee06c80dd01c234ea38ac37f053a1c521d8cfeb076200aa1a4c36d05f60d226fcd04f1bf2410243dc47510f5414e3748747008d41462e08568a09f05dc820504d8636196c31143fb8c823d5c1fd803896332c641b68ad0800f11fc003504b819e01da824c4850809367e11582469b3333c46684d5f9abe367c0b78d98a08335cc0b68d6c9bf305cc6fc45eb8bd6179a7ccc0fd024d0b1e1378299058d3c162b085469ce70a9c363441b88360a1a1f9c3ab08ee0fca6b5c03d00e90d2e17d834a9a4f277417f8a00998f022c0448d6a8abb15742a34c9f8b5e01424dec9bd117606cc4c948d991b6145446c49999336144c4cc4c918a8216342b24c7f820204ca4c5c0eb038d069e24483b7034d240628a88b3920206cc0d788b2920324040d6898a98eb16ec64f47dd8a821f72620c06300ca0caa56cc05104890dbe2df836e93873e5c2be84b71fe522560de835718691dc6237849e8a8f016c10a43fb8a8e0fec2c246cd8d9a199a290c52102c23ddc3b842d385a616f444a498f998e185418d47bf86a61efa169c98f05a63a344de8c7f15b10b4e16989bb131e327c44a42d3931e0b4c44ac9c10b9226fa169c8950f561c244e1894705a6257462081e9192131064e1894706aa0ba40628805051a02941aa866d073231d425287c885a70d54174866d04060b4c1cc87bf183d270e44a87ab1d9e311c4e18597137a19b43138e7318ae25740f48f050c363102110c2e90cda088267ec3530641327e174866d0b4617e244acc9f1382225463fc2e90cda31fa64fcc9f0b9a26f264fce8d112932467d8898098ff16ac2fc4ad98b9a270244acf2f1385224e2228246911f07bc7d8439d86aa0b8c336839c911b18cc64f8f2c910702440798f9890f70384853486980c24142431cad90a0e2b6a419c47707560fc21c8c0fb031e0582035c3910716198a034c06b00d220ca42fc3d71da50d8e1b1838090ab) (q (ReplayFast.packedGroup 6 0x18847c04e75856a05d20d8c1b118ce03640a34e258b823b6a70dceb31d4e11f47538e2f1d6237a481f8d569c132fd412b8b3e9bef26bc28c89a49bdf3fdc1464bf98122032a548cf2117f22a426bccd791b0e03846bf4d7981a6035474146b39b1605dc71742758d6609d2142c4ef0109004e1368d78801f4244009800e813b11bc24e82850139375e76284c69b8f371c6f784791be5371e23e84771bed0f2602683c8894711d42f284a29b5b16948204d5f96c22ebc5418c31164d34b62d8824e9a570fb46954c9983a20a8412f4bb78722405c5db4bd39a5a352a417c359105d2d465e98bfe90df15745a8886e8e6702243994bf98a322a1a5ddcd5f1ab52ede01f80d7028601ca5a9c08b05323f3a579c0f509612a86233812508c52a16859858891b73c9c1c148b18a122a4a3fcc50b11b5124e249835d09da39423dec3611e55124e45887f909261ef24c4c9bb117b14245ea48b186ba0d6471c47f986b20d7471c835506ba263427787bd0ff2428c1ae88b10ff2141c45a48b18a161fe61ae87f9123e142445b47f986ba044c25d84c70ff20f844dd47f986ba044c25d84c70782193c3d58ecf19ae26fa3ecc50b14c91ef61ae906c8efb32643fc4765867e0adc2c3425d8eca09723b5c1f7040a00e23b2c36706da259a349c50b12cd1936055805c86970d841a54615836606ac4c0460d9b62388c09e8ddc8c0f03e46b8428b84723fdc14545b78396414c10d45b59c4a389c69c8e1d1c56312c1d2804f1a25162e45e8b7d137e06ac4974499926224340d788be882722c44c481b31335098e0f487bc83c705b46db41df86ce3d020dac367104105d630a861b0c420e6a037c3e709ea13bc0ba830303be0c1c0f181b51dd6098c037858b15d901be27784f5089e0ffc0ba8303060e077c0f1806f036a098c77580c30efa0f9c79787a91e321264599836d17763d02131cbb116562b8c543836d0d2613f47a041b58c3e18542018581089e1df478684030efa0f9c131862b036a19243d48ecb082616d42e4859715e916d676585b514c62cd47358dd70b922c4c4fb87c9167516d676585b386da3eca209cf4d15e62ce41a3c36d1e59098e31385070c921ea45948bb3176e2a1429c9054836b18ac25a85110369078e03784ef09ea113c3be840307fe030c246817503c60c1c30f861503be1604131850709ee13d45f78b9b0b2e2fc424b8bbb1d7216dc73d426389ee13bc5ee8c01178a2c0425a863904c616445fc426385e2188429c860d0d0243c20bac1750a0e05d427a84ef09ee0ffc1a384130c9a181c24680c9089e0bc41f384b50c560df428c84cf0eca1dac3d085b30b6a141473c850902a6098c16981bd21ad1936303877d089e18842838627217a3c345de46078c0e141c5e0460787ce18ac2c5c4b50a3206d2209caa1089e1df417883e70b1612d42838e610c62133c3b28f0d0fb22fe21a3c44f07fe030c3be82f10c420f9c0378f0d098e33d41e08b1d068e2a84209858b8a0e2f12209c4b51f2a141c5a38e6117022fe41b385390d990d1e1a386270c9a1ea47658f190826126625a8519099d104e5e08b6b0a262adc3334347868e141c5de8eeb19010d1e31584b51d921eac3d487a11e3214643034175a1fe13bc27a83ff089e123406484030efa05d41a38597172e17ec16f8263073d0d1e5cc85c9172d05d687f84ef09ea0ffc227848d0192100c27b817517622f743108bd908263e745ec858b068d104e5ea8e1520e10d1e75d85b704d239f20bac4ef09ea113c1ff848d00de13dc06190ff027639d4313846d019218841f384c719ea0f0401c90fd04d231cc07b810316a63d0432482ab0f621a0c2098415093205d47048e1b1b8e022c2db8f7f06da2ce20bac06101123f3c7fe86bd1eee058c0ba83471b5905d601f8175022d39d63108cf517de03240618b1d21fa09a459e8af706da3ad42db8e74a1ff01bc27784f507fe030c227877d177543f606480c3163a0dea5ddc4f709de188478684c719ea0f0458e8f4d21fa14545708bbb176618cc64050fd97aa39845d8907117b135160c78d44a14706cc60a4d3f8b5634fa10dc2a704350b1e06982c6914b11dc452455d88e2428a0edc1db0ab935ae0678d6a86df0b8c1b7504b807a412a1c8c16d072120ae2df882a998f021c6634fdd86123f72632c0d318c93fc632d818c9f4718c47d1474d80421d32415c3551fe10f6e2de882a814302841ed5095875e42525c9cb8f0a2a2e4a143c44f050e119a6e6cdcd049935160688d449f33065c7cc50fb87120e3c33145878c26161a690cd211d4522f645e81ad0366265245ec8bd1215179e15d84910bcd43e61b08f3c9a370f8476c8d1a8a57145429550d582424352274c4bb09d143de1ab82e7037e0e8287ac12121e70db417d88548a5706bc6cc439d8f920e74248852aa1e338542a84f3d85f62522678c63106ce3f8c67886669e07150461c47b78b4e1eda6e5c5a707b130ae1b0834b02da31f260ac3671855158e1f08562982718a405d83c11e7a41143d446b583e21ad2608cc111826175460a4c118b9217346084d2f9a5e352a6b1c08b1e0535866e58d611ac541de07881c6877741dc1dd50ef86da2522876c2170576091a365c1210d9543ae2d28d0ea1d3387c6e881411a85439e12282b7045d3c9e7938326a1cb0bec3d050e388e2) (ReplayFast.packedGroup 6 0xbee17d90e509720872761c62d0c921ec434690bb1d86125c59f51419d8a0c8289fd07f221b3e047c8493f927e142c4f550cb967e141c59a505199ea3dda736ce6d15f93e961608fe295430b047d2498396fa2f0487c8b4281430284411d07f227902860508cc1102a0c661a98621097e12f418c47e58b9226d2050c4f50142190c180822b067a0d042758aaf1d76187440a40a187ae028433084eb0c9e1ea438887ab0e3a3b3c4c689b520da05c470c8ca103d239f22bfc7e50a16208a050c59d07ae13ac32787a90e221eac38e8ecf131a26d483681711c3232840f480a1006e0c0c2a4822503ce341c1568f5104910286814859d098e006403f80a10afe10fc7838aa08aff187430984210afd05c685d834b06c2338c0b889431e7a22a245ec10f0439177e2ef89bb0a0e26c22efc50b117914fe8868982843b1c4409089490656072c153821d0dd215c429f84b70bbd3ade32e865f0519084e69181e920a108061ca84c704260802586cb0d13e6095c56143d984160f62749c50b12613a2e57f850b12ed22c6458895e9c1713ac6f78a9d15f226ec775902f09ea24aa6f7c50719f7142c4d84cd5938214245ed41fd83fa0f7c1e7820319a91b5667d86d49b633ec46c08abc9a97091c222828c976f382c7498d4b1d2a388c6d88afb8a062eda530c4251d6d294e6f7824893ab2a5c5388a6113aa1f2c52946298c522bea5d4d0cb056f144c5d441a78b7a12a427583d7016e11ac0d38e8a83ab0ba4127824d03aa0adc889513d86b61fb418d913b87be0f3c7bb51359a4629d27c8cf91041244d289cca9703e244de6918fb1158144d61ad91339eee0c6a898c0bd038135a60d588ec93c7278c0f88ace894f129c2fd4b4d87c24142449cdf904060b7c4494afb8c5618b45734a7b9ad21fda4b9c9730a162bea100c201155529ae54b89dd14f642ec5354a4598122c1c5228b4d21762e1a897ca9713ba42c4535512d80a2092263ecc7d225144ae5678af911de428c55e4c7d98fa0d240d988fca2532de41a48b3e962f282c5c290b1162d449e4c88e03137544964b8850b15f117761b585dd1e8142ee12b8f1c8bbb177476387b50d7e120466e8fa5032a42ea891c0bd04523ea25cacb9506e944861fe8582a23f08cc1a0511d817e0bba88dc5410b013b762858aa28f6f12fc0fd420d8b861eda0fdc20d03f600e24dec9bd035606bc4964c518a162dea175cc511dba20f417582df1541129625684a50195446605f81c4a0173cbc3da86bf0f561c741b38ca320163f8a674cce90031130e78a84c2a22f142c4af51158a1626a2338c3df00fe19c236ac6d517a9444e33690d10bf112be0898df6894f129c25780ca8bc3138c2f051118a32323a887caaf1fd544362848b3498d3190c1159025172e31a2885c9910a122dba884c8b90a122482812c30920490bb67d882ed1fc5441e21984c6a20b141c5b747ad8f5a2d9a86bc4eb18fd42f67ee8fe8972f082461f481d83d220725cac5bd188d2c7e4318b1f172a435c1b68f2f0f523b2c81687ab0c4e42f45cb50d79e5e189c3d58ba1217b14e487284b321792e4e5c985130a322e4242ac12110a92e96090851911192e6e5d28b9a8d5b0db47d186ad1e793d260d190d6972b0db479787a91d962e748168b94963f2c842838b1e8ec70b6c56c88048e1f1b947a4434986da0bec3138ec719c61eac3d487b50ec6065438e87110d7e12041a483271fc60374387510389fa1d8a880cfe1158e3f841b68b0e94ff142c53f4c138a6e304a365c1ad0d95416682c87a0a1ff04846f44f8f89763e3a87ecba30a1626824b4c9690a162b6a107c2571841042e0858cf5007107f61ac84c71cfa12fc25e820f03fa00e2869c2f51ecd2d6e38c818a96b32d6c2838b58a1230f4401c45e78bce33aa838cd8120ab07a46e9503f878235f67698d7ca02f0ecc00c500f83e2370a7edd0950bc1374e38b8dd30fed3f667688a969faf3d0c1224edb86ba3b6a7cfc24b1f3e091a7d3c24b048e01547cfc0ed01093e7663f8f089baf3fd47844a858c3a188454242e7973a141c5ca42c385ce0b0a00cc0191bad2fe600c8bf88ed700643b54211803208427cac01921a50b9600c82e49f1f00647c74c69803231a27bec0191f3d31b600c8c6c985b006461642c380320b0a1fdc01907f50b8600c82e09107006444142d980320b627bbc0191fb13b2600c8fd699ab006466a4b1d80322c72762c0191ef91a7600c869c866300641984c8b8032322a60dc0191835032e00c80ca8073006401c4aab80323b122fec23f0bf9143666b8ca1078207a476441618356044c555403b85f60d2c1b0869103320e0c07e817102c200ec2864f4d86ae314a793cd9113c93c862de8ed499db1714676427584ea32822f7c0590bdd3b6e2e280ad05253b26675889d0fee03d468f4785815a062a13ac2750f0934fe2df8d3e8633006418c422d845a3e9a75dcfdb02653ae65e98ddc9d6b07a43fb45878b0e131a741c1e9194539f673c831e9cf700f43b34395872a39e631084c69c2b0d848078ec098770b7c3fb481d85761fde1ae80ad0b8a0a52059c0b300e91fb61ad80c5898e188418d406986a630ec67e8cc11e6a188418281e909ee13bc73c8f7d00d203143fb881d0c9238543f6481d8c5618b440e4e158f563b3c70a85588fdb142c3f64e799876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc21e8e2b1a72427c09181371b91204600886290c921eac7678cd70a9e25642858a86843b0874885835984060d6431486490f563b3c73e421d843a18a432487b50d7e1ea43888ecb0f561c74178831f0a16142401d88fa863f39ac45b42f1a1f241b210ec6290c921ed435f87ab0e3a22cc285850900762caa0b8c0110c5219243d48f1902e208744858b7d1e262dca10ec01102e218a432487a91e321c442c58ce311fe260c7898b3882e326ac2858bc0821b004431486490f521c4449d821d021a05c4628899282e319243d487110f561c740b8906c843b18a432487a9043a043c4e089bf0a162a7a10ec9a91516204448d410d802218a432487ab1d9e1ea4388893b10fa0d641018cf91e6e264c48488531706328466b804f16f6043418f82f104392dee86a81ad16f53cde00886290c921eac76787a90e2224ec10183591e6e39f666b83c11cf933e65b489a919f2246a81bc50b177d24ee49d8b88a06722f4650502f988a335a810c3c117fd2d9e1f08207206d29c629e87ab0e3a29c459689cb07c22d9a596c9bf13a9288651087cb16593eee68c8d8094d319243d487110f561c747c0810f137e230487c8a68821f21f449a810f154d0b7610582dc94f321f453c8909021e2da27c0ca8b137e2f1a3fec20703fe1ff279bc935178e43e45a44ad9851a0a542228ad89d9300443148dc58c921ed435f87ab0e1220bc6bed071152d24ee5e6893b21f22d3a6b4cd231a3307a483949cb8f523b4c6f1410f9a46043c4e54d13841641ca465c8cb0f9623f24e2c05102a927064b089bf1389265e2f48462916726944598cdc87ab265c0d989c08423081c68983d507ca0842689c3591cf922e61f68ea68a9f348c1e0854f1af91e3645c8d190f1a2de2638c62120a115262de8f3689470384251400581ae0012034c35300d10b7616e8201a0fe0802116c5490459270e3358c2281ff03fc4e146d980ca1b621cbc065072d2aa60308c7093c3034c86045218336148237cc40f1a25084637c8210902318b481747b98576436a2c7c0dd21350ef60ca87b88013066c00441f5877a406a003c2a9000d00464e6858f01422aa400881350c9e1ea43d581f510223864428cecf1cfe14e466b89e713c20f0431590449023339470c41f581422aa44e68011026a193c3da86bf160a214473b81e9102104d652b850714a900464e6858f0c5a2734050864f0f561c7476787a9155215ac00881351ad2272c69189bf063207d26b4c0a11552193c3d58ecf0e3a27340088d69026b167454b8dc513aa0dd474b88e5157e048466b8de9078204d4703c4bf098d37161ae8dd71bd20bec46e812115110bee16f8ca103d2093c21c85fa80230bec316864f0f6a1afc3d5871d0f522aa42b589cb1a4607a46b489bf03ea374c00887cb219535a669181e9139a193c3da86bf0f561c745548811130a290c5c28b959c2a2d2a4c2c64f0f521c4473f8b95141920462ce835d1bae37a46e98fbc85f7028454b862d0c9e1ed435f87a90e221eac3c4871d1d9e2aa42b589850a72335c6508c251ad2013c4ea8a6b11a6204446a82fb14b9234e46090f9139e3d3c53248c191821f2c46949858142261454b4d69952e33963278cb18f561e24767853919ae31f66508c45878222f60f48bfe90a32c1473f89f08433374c0f48db083eb21444838b67021f012c38882f3188222f2008c8cb1442012c3d4871105e631040878121043a0cac0088ce5043207d25ffcedb1f7622724c2c0a113092e5646789f1144a43e44ff4ae9878614ec2a848b9932222e40d989ba955302844e6859d038638bc2c7858b12ba298670589bf14a6239c4b381ad1599294e529850b1ad1294e4b781b311592576703876d9b8a1db44ae49cd8c8e13ea4dfc64f0f563b3c29c903f19ad26162e48aa880d33114034497592ea26ac73589be85bb41fc76442cf84520b3c12240a58b8a029416e47eb852a1fac14947fd9db61fdc3f5c2cf04d11f962848984814320bc050459194a613060288294814302842c88cb08143130427284c101421f94180864304560cf4115859706ee3f9c810905f2246298412344c1814213042cb8353172a376a260c0a10b2e130483f87fd0fd5130631386490f563b3c7c884c1224a273425ec621097e12f4762831c939b131c7c089cc89830dd4260898c939b41441e09033063913061b58e96855b0ab41234319957e31f2050c0a100d20c643f280a18632139418c83010c8608ac19e834106be028455784c11e6a04cc85e835b020a189c32487ab1d9e43c45c3893921b2271a18ccae919820c6405086270c921eac38e8bff0a1644344c389cd12ee42c44a74ae98142189c32587ab0e3a2ffc2838ae897ff28f45ff8aff21622d1258dc9270a0e24c2574cbed16ea2bd459d90bb14650d2683f913d09f502861a480a100d21f9661f864304560c0419e907b0602190c115833d155e40945cb8c691d8a0b941dc858889830c04321822b067a2abc1bb8c3f01820c04321822b068204bc2608ec4869315ac3f280a100d2172431386490f6a1afc3d48ecb06922b0457e8ad321be2ba2050c0a10c8e1f9427d4aa1932a142c5be434986922df45b585b316350d261a48e03154227e23f2c4bb227e1f92878c53521e1451e2588464a28b18847c09050929b142c4a65143a0fe3e467c883d10fd9) (ReplayFast.packedGroup 6 0x1eac767870905ba043c3da86bf03620bec2e1849314a613ac1c382bb15b106c605d8647021a070c008813514a613ac2d88e2e826b1a4c566410f8386043c0d887dd0b2e04d43c68e2e85bb07a41038ca112e2296474488ee821b02ec08682dd0fda0f043278d5d225504361cd810d0176004425d8437096e13ac32787b50d7e1ec4346850d14ae4384526450d8a1a16444f5900b157516462c888e91e1e230a2c8c1b319c20f34803450d961a30c456144b795aa171c7a38ad0886f193c3da86bf086e42fc52288ef15f23d3c4f64437a17e2b3a1cdd02b0657004425d80bb217e44aa086cb670176043432787b50d7e1eac3848ce50433086452c41b18362043a086c0110176043417dc5c915a9043624982fb159e14e432787a50f5607a4767810f026a06c205dc10d086e0cac8a180bb086e043431686490f6a1afc3d5871d0e12004454b839b1b01126e1d286f8817710dc086862d0c921eac38e849b01420b7405d834b19c6054c7a4449b886e043431686490f6a1afc3d587091af910de0868b7d0a0e2dca1f7c50b16850e6e1cd8d8d1c2a1f7c5a5439b9476233c3de89fe8657162c66e40bb8fda0f045a580bb169d043608687df00210c66121815485f7081c3ee8493021d0b3e53a8d8d141104d62d682fa821f0b7c2df810f02690436008810d07360c6419582ce86330e6c76387ab1d9e1fb41e08cd70baa0c621cdc01107360cac885439b8c5a20bc32487ab0e3a3b3c3f683c119ae2c5a167c78d19b9051e005802a821b043400881470c5a19243da86bf0f561c7416788cb07362cfc55f8f2a873742ec1b08f2b146d0b3e31686490f561c744df8e0313b21f2c53241478c5a19243d5871d06562c5a086c0110c5a19243da86bf0f561c24086814707de0cac167895f11ba06ac66842cf8b8a12ec24986471b0207a40528cf5010a070c3c681551c5e0e1c21b82bb0c820b3c1cd828c865718b4195864887fb10342088e271c560ff42584437826a16c21f7c10d0c5a19243da86bf0f561c241ac83ef043223721f7c219153a06cc1eccce314cd0d663168212828f13ac008410d8c5a19243d58ecf002204340a388d5120e0bcc29c905919ad051e31686490f561c240a3832b8f563b3c66b817187823a620a3ca77194e2642086c01109d6051c31686490f561c2476781710022124c32487ab0f1206c408685c9170d06c616f85bf0b2e16420a3c4930c5a19243d587091d9e06c40a385c70a1a2e0a0d8c13502e307a46508db114ed051e2868b86826b0b7c2df8ad8823f168c449410d990a14e46228c80809f0abc117401180222734020c5a71c49004608680411cda04340208b0500222c240b886290c921ed435f87ab1d9e047c0278a96823f3e843f6404f95fa23cc0d98b05130a0e1c15d8eb518ad0106086804f224a013c0208171021a273400886290c921eac7678ca10f6a1afc3c4897306b224fc52985c7070e09b46108441016e3a2a027c04110462732020c171021a273420480110c5219243da86bf0f661a3c3d58709026a013c52c8971104a23bc5728b030356436408981b10bae0e1c0a38315028a0a74020811f10d1013e09a8171021a27340088629063e013c4b9431f92a2142c52b404f838619243d58ecf19ae0f04650804f03d21e24612853908121ed435f81ed14c20e1c7178ed3084e10dc21e87a11c4e34ec2da8d3905f20fbc5544135821a273400886290c921eac3d4832b063e214409a432b8c5229645818c7b10be411c55e431f802218a4109ccb10c9107f629c902e82e3043400886290c921eac76788e715a22b4c5678c7b19ae05c456683c10fda1a4a0b8c6490f563b3c5678ca103d2335c3c48a4f13c640844b390311565043e2d68d4a821b273400886290c921ed435f87a90e221eac38e810d021e169c1ee82dd041a084c54b89d502e2234c68d8a6a82e3235409081371bd1043e08689cd1046043c0fe8011139a04340b886290c921ea453c8a71063e44145bc431f937e235485c8a5c82e318a41ae8ca502e20f5c324831f14ee0f645c1431f8c921eac3c48ecf063d07f6087810d139a004431486490f521eac3848b85171207f450683d70fda44e20fec53710ae2dac42c8fbd16fa1024388835d02e2375c54b8de905e6378c2d68437087a27f419584b9096e2e2c6f2849b1a69043e08689cd002218a432487ab0e3a3b3c0fe810f05e2208c53483d70a7a1ea438887ab0e3a272c46090f90edb29942838a6285e3288466b8b2d07821fb2087c1fd021a2734008862906ba32940b883d7021e0bc21ecc53d1395043e32487ab0f123b3c087853d139640cc71f410f8c921eac3c48ecf0f52043c18fcca10a7222f2178c3d70c921eac3c48ecf1f0214f44e59033151107f608689cd002218a432487b50d7e1eac38e870903fa0f5c3f68a97130a360410ecb95148507f6764810c82e30d740fe410d939a00440868171131a18a432485a7043a14f40e183dd0b4e272c178876d1c5d0bc62d383d8843b070c4de8e2e821b26344da821d021a273400888110c5219243d487111d960bc418f850b0b8e069c49848119022142c2e381a7178520462e389ad034f16b40d3421d902200444e68171043a382a408c011139a04340b8821d0c5219242ec84090f561e247678ca119ae3094027854f1022175c0e1895d1c5e)) (q (ReplayFast.packedGroup 6 0x31418d83050b5e13dc56285b51f1645022ebc5fd0bed16d663c877c8b5f080c008457391ca0dd40e183218f1a388a062c0c506350b3e0088e50818b0b3c10180c5227610cc09cc37502710b3e1018321017241ec16781398272030c0e185270b5e34bc2b9881b192a20da2d7c7d70a0e1f4a2a7c54f11c90c8619082091f1644ca2c8c0c92239104e0e18999082638c21a9c19f1c21080e67e820300d20d4c18d87f30c4244ec263457f8b5e343a2b5ce611d65153e6ab8e2f028237a2299c50717d514363cc81648763125c299425f8cb20ec4235406984be13b40344299811e025405c80c3228d01a6034835319820a6475f44d78172070225bc57709ad111683f8298886f183c7a6425fa286097a1f7c3ef1a850f662c985ab07b1097e034825f09f510be5d587e087fb113c10c43ef9cae103c72d43d99a1e07521b4c0cf01ae35ca1b2ce951bce0c9472e434b8af642ca195c64306790c7e01f803d1ab50bee8738398859f321c19042199a4208643b08d5285330f4416742899aae3ac42078ea684bf1394335835304be0e644c783530511097e1a9866b00d2097a144c23f064108767b4821c84bf40141bd9131074108765e185192191086668a840b1a99084e29481ff81920dea0f1cd0d1d5d06c62928d0083333bfc60e410f8c763a6a057cc2d163a336202bd07321020f842e0900d1a0e015c00c81ff015e02fc074901b1e1903fe61083a708f61ce2052d0df169100ee0da81e305fd004601d80a50022344c008803b0c9e1eac384907303d203fc2838a571f622aea07fca551f622ae2008c03b00223e2c8a191250afe14e43d28c7103d20c72008c0ff0076004432787ab0f52043c109816b027613bc0d881988427141c70c908d1da106c638e8709036229644f68abd1a3a0d3c447825701f61dfc08b836505f506c64288a5483332b3c4288a4e81ff00ec008826b0c9e1eac3d48ecf0e121e2407f9125063e14e43d28cd7184a084c0f681f30782207c4b784ef1da614240888ae31dd6411c27a896915d215f40d88751114a111c23c828881ff03fc32787b50d7e1eac38482190331084e28580ff0c9e1ed435f82130c560864277896a843318ac2778dd31e522b940f48e768427141c28580ff0c9e1ed435f87ab0e1225b40ccc213043103fe32787ab0f123b3c5668acf0a1614e43d28cd7188a259a01dc0ff1a2600ec54b862d0c961eac3848d8103d241cc07fc03b136a450c008813b00760cac1b48a971a4618b432587b50d7e1eac38e821d0c5a192c3d5871d0f521c441798f391a46012c6208e7f03da201c4ff836106963b0481d868b0652066414c825f0dca1bd429b80ff208d0da601d8b7d06d2142c4ca436980762e141b488591f210da601d832b141a0d6673f8a96865720bc01d832b00222a841ac8a9705e618b432587ab0e3a3ce461583ee86b313bc316864b0f523b2c4ba432b807618b46e2803b16fa00ec1958b8b0c5a19243d58709002213d483a8b5f152e125c2f582bb14f50cae01d9075187632f454b42018126023c14941d18a7231f4640403b807613bc00841b1984a30841528f52807700ec6898201007606c40e8882f0a7e42ec3d18a3683a318b432587ab0a7232041e084c720da12cc87241b1a28600ee01d811f87c2420426390731f161eda01dc3fd0402074401d862d0c961ea438887ab0e3a00445228a2109ea2c7c2e58ec30b8e200c51b89db13f6125c1798d2319c640ec2cc8123195d00ee0e88201023e00ec54e91170e2e068c1ec403b8402074408f81b10c5a192c3d587b50d7e1c746f789bb0a1200ec29f412386d2048c194411f8c5a32042a783590b92047a0e8c1d104020cac458862d0c961eac3848f1f085e26ec0bc8cdc885f142c893432b937e38e2178ca7f12ad0746100862d0656192c3d5871d0f523b2c76782f107fa10bc0e8856b1cd644a20e8c011027610dc85d81d113b510de316864b0f523b2c7358b3e83a3348c316864b0f561c2478f804b0f521c441798c410e3a17fc85d83610696338c78e903b14821a440cc81d118b2175c07f88f6885f18b432587b50d7e2afc1c043fd8c5a192c3d58539190226fc1e084c7096643943b6432b8bc609ac195839b83d230ea195c62d1a46321440c88170bb90806100898c862719243d587091f750bee3c386b885bb0aec3b942cf98e20c6a100c2cf05ba0f84839820103d244d216ec3e120e608040f48d231ec90b3e31686490f561e243848ecf05ba2de429c8cd719420f040f4839517fe0b3a16ec2dd157e1eb216ec62d137e321464081e90782141c1ca8a72842336040f48dca836318b432587b50d7e1eac3849070826b06ac1ea411f9dba258a086c155087a340a05dc5e70fed004605d8011014b2b4c57e90e1158100460088d130655004605280bb021a00443ef810fa24a24fc73f831e814b0294108810f014a080c0508011092602ec0868647026a193c3da86bf14a617141c382bb06260a5422284eb0b6244b2087c64f0176043400880a5026a028408f81c30f561e247678df904a2124c2df820305be0a548928a5309d6335c610889300a20f04220842f132d02960088493017604340e1864f0f561ed476787090d7e0b7408781b10fba04d48928a530b8a02942758cd7070e2c7c15d83fd052a014469c41b1821a004424980bb0c9e) (ReplayFast.packedGroup 6 0x33d477b46b9897e131400c80a916b51a8e31f84698c3a188485e43df8456190c01083df1cf23fa2143c44f050e11a2349c59d21051a461778ee320b9024e049808f05211a2e05580188c6f1dac7ed8c6c814f029c25645d79fde3fdc19e45b3848609043fb433f86ee0cfa2c0c0a7040a01fc86344ab80660c1c1118fe880f740f403d4463815212aa1fec3fd08c512ce7f6904a8907053c38b44418022094e050825286df19b42de83d71bf90c3e2c484270b010b8605683570cda0b8c3cd8f750441094e32787ab06de0b841e08ecf19ae051c18785c5015a0d5c313818b02a6094c1c987f703d2320a170c147061e193c3d587890e12171444e8ceb2052110424182e119a61fdc12881e9184244dc54b436f828e1c5c187c14706ae1a2c0de81bf061e16f4336879b1dae33d426383d70d210c3e1b781470d16193c3d48f191d961eac0de8e99098e12cc3138ecf0c6e16cc29c8ca10f420c3c54885c90bad18de38485b30b9218dc69346878d0e0212345c68b06df193c1e087ab1d9e335c54b906713fe0dbc4f84691810a0552345ce99028e0d5c32787ab0f523b3c76585b319ae0f0434545b3952e419c51d89ff144a16cc4f8468b830e0d4e08484c6832f065c1a98dc0832f065c0cd8de68d0f03bc79f46019ede20821b7cf2f0f521c443d5871d0c4e0db482b8c130e1e1dfa0a3c011136a17241ad8f2f0f563b3c4da8ca103d218041aa87890cda0b8c1b78251184211040a3879a8ccf0d7c77346379e5e1eac38e8e7f152e17248978a5a8c03028430086670d0e1832300c6010c6e1832343cf2f0f561c7473f850b152e42c452b46678cce142c4fc46679cfe1f6231bcf2f0f561c7473f8a9721622542306c60d0a0e14244a3460d9456142c4a24601928239fc4a945fd8a2a268a01dc7ab0f6a1c2438e86bf007517de4628c13119917d617485971b3d175e5468a5b1e222382085cf8b021516be05087688ae7012c36c455981be3fea2a7cf35026d0a2e11a828a82df063c0b7453f898e017467440fd890203f21d6cca90759148614f8686813b035404e44e1896a411a25ec0c906ed05d67fb817504d200cc39244ad80422d6a1a4ce0702650cae16d800a864303b414a4305a0d61e7a0e5c30522020fb4270405f8396414c02f42099752173410e42038766043a0a8c2b30f223262087cef5107d03160628aeb0c6a2c2a062c6370c722f42050c0a109da0822050c1510142043c32f8f35018902860a8820301420314180864304560cac5cb902520f62abc1bb8c6905ca0324190858081430d2405041518412031431f8d911e6a198432f9079193a05421adccd50a16141c4db420b8a0e28da104d1430141069e11981a7010907e605c808482a30c0479a8c3f0cb607e4105820909790286728882f1a260282096cbbb1b41028605080c50602080c0968151005e00c4061854b221e33620d3c777067905467c58f35187e196c2618ec4825b0d6c0628c5b034e191c27d80c518b60d6c61f81e90c4e04b432487ab1d9e1482096cc3f1e6a197c7c58c5b0b7a080c762812d0a7e12b40e28151047a09042fc453f8b7a175a15cc2b90be90d6e0508203018a316c2ac81e90a7e0d6c885453f818a156410181e90a9e316c1ad853f2212428c4c4454f8406031462d84ef0a9e2632290d07d18ae14822accc3f0189153e31386490f523b2c4da906d191e172410e44bd897a00648268f150bf914863f8850910fd104e2e48c0686b70d6c3248c850f561ed476786bf18ae303c5a78a471f4a2e221adc6030f490c862ce8a84863b3a4c45f431b9192142c4544317a116359207ec0fd0a410c0e7b98b6c85d73fdc2c142cf819208ba12ecd61027e32da0fac5c50fd5069602a84c6827341242fb40c5818a13dc34540c586420f5c18b8321059e080c062837506b6197c3308f8b03ea16ac799863d0ab20bac0e185f902720c0c0d28ec504ba0c6c1ba81c301ee36fc6c78d711c650c6e0e1860d1fea375464b8413051211445db425d84ba4404270854f060a3fd469541f58406031418b866706420f04167837506b6197c33081c303ea156418181e90b5e0c6c3008451186d07d619083e31f1607d4063824101723ddc18e41f58406031416783170cce0c841e08b1906b6070c1f18f8b06ea196c32f866102723ddc18e84fb03d208fc0fa831b8ae60c6c72841f58c1a18047ea8d2903e9199e10587c70c3e0c72181c31d0606013a300c60d1fea37545db45fd98da0c72190c3170642177679985b58c26131a190c203064203122c5c0550109156602a83850c020212167c0c504060d6c32f810f059d0c860088ac506ea0d6c2da8320862f15641eb83168ab30c5c2798203064200442ee4321897a131a18bc203018a0d6c32d865f0cc217f40f481f90416082418b8c9d0d16043c1ba8f8b00322aac2a583c10c4616bc27b86250ca2070c19081c30ab21dec7658e330b161724333852d16a11a2e062820306b60b3a2d7d101157e13842d78c5709da13dc3c183050386239435183ed082a04dc68246418cc211ac23480ef1ef917f6062831d0cc232748a245eba23230722f3cd1f08d10de606483788bbb228c2e488a68a473f14291444589921be2062c0c5088a1fb406245af957e2b1418dc62719050c16564836d156e2c42027c24f009e092a062c20306ea))) (q (q (ReplayFast.packedGroup 6 0x286c17a8ba308fe2d848758ba71ece2eb20bacba302ea36b433584ac82eb43f417a8ba3027605d4256cb6108ff06cc235847d89da10b20bacba7175a33140f4817488d7213486f446981422a0a21fcba7150639fc50d843f03d2328c593443f815a17143238edb04a220146af442d971e141c5c843df83e23ec4386868118ad0f762d58c35029e07521eac5ab20710f3e52881f113c907e600f81f8879703e433d439f863e01d21c4c51519e104d61ea81ad026a2dfa1bbc4410c860cfa1a0ce771fb10cfe220833f0c3a131c1e08441067e14d4692433f8b2e3d1219ccd511aaa140c69b41d783ae028410a427b865a3e4c13d432d88de1bca161c40b21c50a8e361827a85273e343a984cd08fa423c221428991da0dac482424ba0ee0632118cfc51839089e2028403017e4292106d0950805035e03080671a9d0176240847f1d49001e02e84fb000e1d84734865d0b3618fc25586a300ee131c7d387730c6e00d47f3824d1f5201441c280bf1e75001e003805d00ee13ec35184c700aa02143bb86e4800f01dc02e84fb000e18fc06b835d1f3a0d047e98f0881af1dcc1228fe70dc9001e03b81c300ba13ec35180d70c7e12ac6c885251f1633d401c8fc10eee0ddc06484b1000d035e20280c906ee1b92003c24b1726001a02ec05d1b2213ea02ec05d01ad08260ce886880bb13ec31f822700ee171402e86550cbe0834104823704661302106c0ad0cbe062c7e9820c841308ac27d805d1f1601dc31f822305460824102876b155608c2104c22b08060a240e1822309f638bc31f86550cbe093c579820915561314326420988060a2429281c30b8a131c36c845d01ee0a4c1048c330f9e050c6ab42a3838614947178b931aaa36ec0a1890e80bb08d411d822305461a2c02e42a384563e2c27d863f04460a8a125c5250386312c6ce81e31522245448084ae83c7078c6aa40d781ae092a156c98b1c75092e156805109f618fc32a865d0446092c00c846b00fa179a125c22b09f63e2c156863f044601541254209922a0822156c4fb0c7e195432e8f8b00ee088c15686c50a8e341a156c63f0456089c111824f05de039c02e82a387c6092e2628231007108266dd8d891ae238b206bc0d700ee08ac104833e84630c2478b420d86ee431206bc223045616c431f8f8b0a96188c67a8b1c80ef002c03b80d70b4e10242a6837d06460f741068187169a397c74f8e7105661ba445086750e0608c411e8e870eae10e475842319aae010c1e541879ff20ab203bc00b00ee08ec1198b4c80ef002c06b85a7081215341ee8b4d1aae3a7c11880431d0e036403b86970cea0f2a06bc0d70015017602e801881af43ac27d400b8016035c03f810b04460a2c883410b8866006206bc00b01ae190c11586930b3a12ac16d824b07be085206bc2a30216002c1458186800f35547168e5d1d4a035c003418785b60b0c1ab818720860e341cf42c385b60df41618389071a0cb419c8528865b410c12542c385b60cec0999043098e00cc2a3824a8547042c005837d05460e241c68755030e14a2151c10b05b60774118823905d2002c2bf8409058611b41514187830e042440a42a3857614946088e971aae3acc7388e491b7a068410e808b0546012c84f85988217002c085824d20860a2e3098468821717f4005810b0eaa0a2c1ab81870212410c21684c7083a149470d428b86fa14a2085c5fd07160cd4196822306e2002c085828b0b022aac00c8623079e152a145c223051612b4127428b84461ae4821410b9dfe070460d8f6101e6042c145824f087e13141e7810e8217042c1278547087d042e3aa8235218e3dac555810a8bfb002c8678133020a2052211ce5708fa39721cfc33b04960ce63a6813284130ce4387400b89f618fc746866b0df20dc400586a3041243dc065870f0c7e0d0418484ab0db1082639c863f0df23a343878f6b1a1e0df4104838d0486108a104c00b0d46343c10485d7017e0e7a2ebc0c7098d0e7e37c904f1a1e090464f800b0c7e3a343878341061212ac7f78f6b0a4a1a8c1b8837d0196033403e869d073e20042ad42098ee60912005c6f91a1e18fc2558d911d1a0cb411d82350472002c2eb835706fa149435c86231aea08246aa8e8501b20e7a005c6f91a1e08ec3aa837d00163bfc294cf6b0847149468489151aaa38b4708873f1b75002e31f86f9065a343c11c823504761d541b884ab0a52032c06685d700160df42118025202d108e80d839f1a122452005cd910df218fc74684ab1ed6002a1cfc39f1d0a39bc2118e468ab737dc28985fc85bb0b742ad433f8eca0cfa392c6450e49199e5ce83ed17e5156e79787b30d623d0433383b08a83156c76c41fb8c7e163432a865d17d235dc32b8541045633bc7ee83af03f506160c284c68ee718fc27684ab0d461db62a384c6895b085436284ac85a31f147d9417586aa02b467687f71db606341688f0102e91da66ad8bbb04e636a23b0c22b0b360cec7e08d3d09c604ca253c5ad094d1ce64e1832b19d91c9618490268e1f3aec78a813280173e2c1b8838d1dfe307460d800b2036119438783e3098a2c74085470fa15e3c5475d46f989da1be43358d0f1b2215fc387816504721b92387d1311dfe30741618c1b182e0e6237cc66b06ae343c86186e48deb197433083a08dcb3f0479846d99f16) (ReplayFast.packedGroup 6 0x31fc26486fd087a09041218e5700a238dc7278d7b04e621ba00dce5f010215fc6a1813b0876090402882431c6e369c6bd8e4f010e03440bb83bf0d421bf486e8e571cba108c0338195003502062bf8d430276016602c810500020014263405986961d1472e8da7000238040b68c8700a238dc6bd80d11cbe090c72783bf0d42339c72b842300ce0a7c3994005818e10cc02a8f9f047a3ea2001c00106960212000c003010235ec0718581010235ec0718d4300c2039c72780051cba000c70f819501d2396c297847300020164066901d0d2a1a6c34f86770cfa31cc0dc86f11c020afc39940819b4e03a472d80051cba000c70f852f08e60164066804502ee3de404d4003817a02fc60d8d7b000a39740018080813b040c27190ae800b001478d40439cb202342c740058086001426d8e56800b001472a80e91cb613242ae873d0e8e0272021c4c9000a39540748e5b1a86136c72b8043093500160748e5b000a11c42f88e56800b132400080e91cb6039426d84df1cae374410480ed1a8600143af8e1f1df63e647008887037606fc80440ed8412395c02c80cd01da03ac7278e1f03220a7c0074209832603ac2378e1e8327350c09f8da681cb394c05c80bf017a064c70f8c8b1c9e0a740728d7b01d6350c01e808700b2033426f82091ba1064e72984c900b203340c983bd1a8603b4727829d09b6137c72b8dd1001e11be09e8da6877b03a40028e5a81cb03a472d80e301ca350c70f800589b6001472b40f188de396204ec0e30b3235ea000c09d1af60004078834b887a397a078c0e91cb603b472780590bca21ec0ba875b0bf61d1c2fe4001813a35ec0008e571a8603a472d847100b20334078904a84df13242ae40f1807a1a5c34f87470cfa026c285849c813b016407180e51a86387c2c0901d01d2396c0008e5708e20164066869f0cfa027424f40058992137c0028dd0813b039c72780e90bca396a000cccb017e000472f84db084e0d2c62e40018002000e72e80bd017e03a472d852f1c3e306c6bd80f11c9e09bc05e80bf01d2396c2978e1f183635ec0758d4300b212cc37540019cba000472b8003013a35ea040c0eb0101027604e8e4f01e2387c0768d4301d2396c2398059019a42dc02c86730b4d0276043806701d2396c2398059019a0a7c2f284a30ab21d6c3ac8e1f0e8e1b1c39980eb033e38046a18dd1007a1682001c0011cae019c72e805901d2396c07380e51c9e387c0018e59011a0a7c2f285588007000c34f867d00b203a472d84730139000e0718d4301d2000c72d40019cba0ef4000400388ae000a1dec0e91cb611cc1de875b0e8e0a7c72780e701e212dc6bd459981d612de2cc8e1e800742d472a400181d2396c72e8473000235ec07180e5077a350c0308e1f01d2396c2398059019a1d640018733027643a470084e318fd0ef602c80e91cb60276066849c800701843ae87590ce60ef40018074800303a472d8e5d08e60164066808700023744031819f1dc100060748e5b1cba11cc02c80011c3e03ac73d8d428103350c01e80e91cb611cc02c87668003021c0748e5b1cba11cc02c80bd096e132433d83bd00c200046a180ed1c9e020472c809d04df09ac139826f1c6e309c725408180c2350c040844e8cf701640748e5b019a220225bce5d032a021c0748e5b08e601640668ee100b201846a1808109c6217202cce5f0cf603a472d80cd017e332c3408e5d0d1639543dd83af183212dc26484e31ba2018c0cf869300b2393c07380f11af6387c874852f1b4e05dc3d3889e80b3397405e80b90d3a35ec02c8b1d06f61a8e3328e528d3b03a472d85e51cba067c03184750cca394c73a89e11c951a4e0748e5b08ea033407680e31c9e35ec14f80871ffe17f2345c6811cba03a472d8475019a10446a180ed01c603ac7278d7b1c3e17942fe852f1f351a060748e5b08ea19ec20480cd017e17c482d84db1caa39641ff8411011a00d40128d4318d603b40718ce71c3e393c6bd8dd10bfa0a7c03181911ffd19ee0748e5b019a0fbc72b80ed01c603ac03384711c9e35ec70f8e5f010e17f43508747053e3ff41de818f03223974326ce011ba2053486e4637829a37422fec047048238da074c0e901de35ec6a185fd0f3e03cc70f80e91af641946d345fd81de03cc2c045a78afe35aa2d0c101013605ac0b345998e86369a2c0ce1f1a8615fe0a18da68acf06f4042432b8656270a2b2c18b04a2324a298c5990a621cea1b0c36102a5151e1b3815289330b046fa4135826a12621a1cb1d068512be2e186190c1e185c30d865b040e159425785470056115c18cc3190529151e1958aae82a702b41ae815284c70d9c056815382a61cb438e8c631041054e6db8fe303460aec42187f702a6098a299c4a50f9114a62d08e24898314cc5fe44af8ace196431144ad81422a5a12ec487019504b612e8769025910fe01c8b1d1f5909b60f490ec82eb12b44d08175175e09b45b08069087e09b45b08069150605d45d78f2f0f561c2483981e9095d09b60ba8baf1e5e1eac38480a1150609b4257cfb1164d09b61be8175175e3cbc3da86bf095a26840f48b271abe3f8c128826d1db6286a256c509173111a67418c3882eb05d427b891282eb11a40ba8b26864f18cc1938fcb1e5905d65d182f502ea13b456f842d08ff0db442a417582ea)) (q (ReplayFast.packedGroup 6 0x1bb46a180591cae10a422740598dba062c04d8003002e395436f86730dda350c7e48e5d00f2387c2ae834b065a0a4c02c8dd08137005c72a84090816113c72b407980f235ec2298e5b050a026c72b80e9089d026e00180171caa026c6a186ed0d3e19f434a87530ce6036c0308285051e03346e881011c02022407b819b024d03de23880171caa3f3c2e782c2819b0a140668003002e395404d8d430dda1a547c68443024d03366d380f701f20332142c0171caa000c0c586950dda350c04dc14f0135062e26480171caa1d4c7c6855d1cae136c0408e5c813701e40768d7a80f3005c74c8078812f333c0c54079812e005c6d3800100f238040b9804501ca026c204844f199d026e0008017012e369c03c8e0102e601140728d431caa013404d40e59de2053c21c802109f603940e04079810e369c00181011ba203e405a8e5d033e01e444182972142395c21184cd18de033c069826f9a86393c1218e5e80f304046e880b51cba067c6d380f900c6021c00b8e55009a000c0008e5b01aa09bc2398e570912113c5fc840908520a5c7c3807884df102c23880998886133436486d70f29005e6d3800308ae35ec00b80991cae114472d804501aa05dc0b98e1f1c0211346a183ef073e1a540808dd10526049e05a8e5c820304048574103891a0edc80d4083829a05ba022c0450106090472f40839b4e049c07c8dd101f63804081804504de0a1404190d6850b05347d3426f808a369c09380f91ba2040c000814d018d01166a18da71cb6035402280030f01049e72d80d51b4e01140018c768207396c6d38045000639543a5874f1a861a947e486bd022e369c07c80fb1ba238040a686fd18fe09bc72b409b8006062a04cc41d089d01be1d784fb098a01bc31140819b4e000c26484e30fea374201ecd431c6e000c04c8e4e802f005c2188e5e802f13246d38003002e026c82d84e31cba37440cf8ff30d823bec3a3869b1ad6350c2268102802f0b2c00b81271a85005e142803d002e387a01ecda702ee00f200bc4c91cae0a1406a80031b4e011403a869f0cfa11c434a875307e2005c1588dd102960202158c0030ebe3bec2388da70002418c2218e531cba3e5415890a71c9d049e22b8d7b050a395c23884c9000201540428da7000611340a68e1f1ba21d0c0c881270d410a1624884c91b4e00041f78457089a00146bd8e1f029a1d0c6e886a51f2e227a04dc40920b6102422780011cba0efc04d805505090efe204844f0992122422884571cb635ec06a847304f6138c6e8427b810e369c001800101f2067c637829717f1040e3a18e1e8137350c204844f0992369c01f80031c02114422b8e5b04f635ec06a8dd102e6040c04d416f9b4e05dc02280031ba203e439b816e877b19a41c9c597196905be6d386a50e8503466d3845108a60dfc72a8d7b0d4a1a9c3a3808701a23e5c33b816f1c020e4c37e85171ba2132444f416f9b4e000c07d8d450a0e05ba1c9cda707263bbc26484df113e37421c9ce5700ce000472e8423032a3ff414b8f7c86ff369c22987431af50d2e26484cd065a31fc6e840439b4e000c38a837f1af606e422b80430db90cb6266863685ab1bb481e832c8597114472d40f188ae03c424e427b89c60fba104c29f1c9d062e6b580cf0e6101e66a1800300f1049e3a98f8d07e2005c093403d81be000c01e87ae80f7037c001807a820725e47cc401b9a86000c3a4400d8006149448a8e5c8007006c70f813b0002070400d8e1f0006396c0818d431b4e04fc6e890a906ae040c6a18da7027e37440068f55031506ee0508077026d046e85483571d7e0394080818a820700340018e5b0036387c09d8001070a10e4778802103823afc072c5dd04620d5c5ad400d8006396c00d8e1f01ca02a40068ef11a8500360018e5b08a6396422f801b1c3e03940be8e011b4e03ec0b58ccb027e374485481bb032601ac1c98e5d1ca6393c23c8503053a036400640038006039600d8e1f027600040e0400381ca395c23880030922006c70f813b0002332c0be8da71c02040c6a183ef027e00fc6e881c70376046c72a83a5041108f614584c6841300fc0c18445011e04ec09b854f00ed06ee0cd8e5d0327137c292411b9a860224665846100d60e4c7298e4f053a427a081c003027603b61a5805081cf019c00080c70482395471b83a5009a157439e86751ebe15c41e481ed02350396001813b01ca10a402840e59b4e350c0728e55027604fc6e884e301ce03a62138e5e81cf31fc7008411089e1e4c2168e59091a3974281851504f5039600d8e1f0276332c6d3813f1ba2138c04e841d026e0a2c7d580099df2397a001c0091ba2064c00180e51ca900260018e5501ca350c004849107de006c70f8d7b02760202072c01b089a387a040c001010100260728da71af604ec63f8e0102e604cc07b80031caa1074273844f1cba002472c40e59cbe35ec0018e550922006c70f813b0002031c6a184e307de020601e90990d2e1d1c06a82d50135000e6bd80d5000610446a18e5f0482090c71b8e4f04e6011c3548705053e0b2a001cd7b0006350c0248475216a1d9c34b87470a161d3a001cd7b0006014c71b80811cbd03368578dd08103090c72780470d5619f443d40038276000a00dc01b08de374200dc57f1a8604ec0408e5f0036396c00080c71caa) (ReplayFast.packedGroup 6 0x9e006848d1cba37440cf80171a86036c0648061000a387c0078e59011a369c00180270d2a19cc7c690ab0796394c1918372804f005c6a180db1b4e00fc00180728037009c00d80171a86396c06d8da7007e003400185f11cba0ed40404027801a397c6658fab0af615dc2cd806e8037003400d80271ba1006e006845d1af612140078e591cbe11ec00b8d430036013472e401b802e350c0678da7007e000c0cf827b1fe6380436081730e51005e00b800d000a387c0078429029e11340288464802f00340028e1f000210940a7844d00a23a64072400d800a387c00b801b008600340a4838508720f1c08d400d8086001470f80171996350c0068ccf0296202422d819300d61a8c72e400d9b4e00fc006800f1cb2395c001856e8087010c00d80051c3e05ac0228d7b030605f420483ef1f6e31aa021ce5b0086036c070826e8087001470f80170006369c0078e59001a395c41986d70d3e3f7c6a18149003605ac0228d7b02fa380407d8e5b011a039c72f401b800a387c00b800102960702006c4c9000a387c00b814b0019005e0028e1f0002005c00d84c9029e07040b580ed000a387c22680011af60394022401b9cae003c72c8dd10086006c360844b114a20cc00b8e5f048238dc02c85011c010166033800f1cb202346d380f90756012c2b880051c3e10240008059038a369c0258f5f0e8e001470f800302d605f408a8d7b03d6027a02cc7191ed600842b3401b801e396472b8dd1075611dc00b8da701f2019c04680030252418c1918e531cbe090471b804b003611243a8857d039a307c725401b801e006a021cda7001e39641d5847700061cf43a0844b1df6112409490630646394c00dcc1f1999005e6e88e57001e39646d380031a8600fc021801b002e20ca00dc0430036369c6a1803f1ba203e40078e591cae0eac23b8067011a000c20483ef1cbe013472e819f0886174436086c90392112c36b844907ee33342ec8c6f01b2033c7278d7b04fa3bb2026cda701f2001470f800f1cb2023400180011996123c22e845b0bd200f46bd80cf18de226c0ce8e011ca605fc03581c48087350c6e88e570992133472e80431dde0fba021cda7007e003c72c8e57075611dc0018eef1cb6036c03a86950d3e1d4c361867d07e6421c224401b9b4e350c6e880f9001e396472b84770006395466780990036397426480431dde396a021c00f1cb211dc00186ed01b61a5434f89650d8619f484e85c70ee1006e0268795002f1d0436b8efb0d3e02cc7f94005802e026c6bd801b000a018c0308dd100b6350a002c005002e396c29780df001e396423c8195011a369c001804302f21dba021c017013635ec0218e55000a396c29780df001e396423c819500060a7c1528e4f1c9601640c085e302d6128437181b680b705340284059852e005c04d8d7b008639540008ccb05560a947298e4b04fa118487d82ee8087006c00b809b1af6001472d852f01be003c72c8479032a023400182d51a86014472f814d0486374472780630a41006e00280171cb614bc06f800f1cb211e46d384090036395402683a70231006e2048017013635ec0028e5b0a5e037c219801b0eba03c200bcda7002e39540268005001e396400180591c0203ec0b685030086045a02cc01706a5010e7748390807b17cc1044017812e425c00b8f551c01009e271841a802f350c6d3800f1cb22bec002ce5d001e39640468da70006005c72b806708ee0eac03c8059000a396c04d83ef01be102c6bd807b1caa397c0288243048205347278e371ba2012c07c803d053e3dfc013867f0c72132c17e81cf0d9900f606f800f1cb2023402184970dde163c37f400580b2397403c800f1cb2005c72b83ab08ee019c0468da70002332c24384b10bc60014667807b1cbe17cc72780dd053e3ff47e1844b0e8e1c142248743199a35ec2f482830dde3d6472940059cba121c03c80010962003c72c80171cae0eac23b8da708ba35ec0bb87430d421b0c224803d0106001201ec00f1996397c2f985e9007a333402d856104fe075a02cc0591cb9026e6d381770089025e22e816f1af501ee0c781910c99016629280171cae003c72c80591b4d01e600b8e57001e39646d384090a4a016626484df106603346e8401781d2136c24683ff077217c4263400f9b4e01e470f800f1af605dc02280170842016482d8e5c802f003c6bd80791c3e369c0bb8045002e3954026800301a2025c6a1405980f2387c0078d7b1b4e05dc02290a101021b043a3837e801f01e470f80f71cba06542298e5b00f2387c07b8e5d0a5e11cc02c80df08b2005c72a8003199602d40b581b906fa003c0c586950eb21bb424e84a11a8610242f18f5100a2124c27883d2801f114c72d80791c3e03dc72e852f08e6003c72b80df0136113c24e842900f6350a07bc00f0206395a05ac0791c3e037c0018e5d00b214bc0db400f820203dc2298e5b002e3954205847100f2387c06f8095000600040658297016a132426f8dd10322003a080c4531cb6005c72a840b08e201e470f80df1b4e000c72e8059032a14bc0db849d02da1d7403d8e011f92350c1a5855c81ef114c72d80171caa102c23880791c3e037c6d380030916397402c81950a5e06dc24e816b02da1d647008293185e3742066cefd113d016600b8e5500061b7c36e86730316)))) (q (q (q (ReplayFast.packedGroup 6 0x4a632c82db138a0a52093c5c50236124c100808f19b215e432284bb1d3233d439283308237124c04780af09da046c2d885bf05be0a3414a805102aa191425d8cd903ca152c1d984c6823702bc276808f0c8a124c25d85c51f16049c66c8ecd0a9607940f0828d02360e3c7c24127892612ec32c83a3098e015409140af897602bc1f284c6815f023c2578cd90a86124c2e18207040202bc0978c490e4a342c09382391699049e10385451fde3ada047ce99024e0c1c1848129011e4242094c307024e0c0424984eb03ea17143ef8f8b163a32746d18092824f12ec67a412380a20c84042411b85be19ba08cc0bd200104561d68d8c8223019473941078baa2892081c121121d04062d28bbc81ff100c2028037059d03de0508a8a81e303ac0d2808481db028401e40e98142025a073cfb100f103966508a9681bf419c39687971f05009e07280788037313c3c4801b1d9e189c06f81d100363cbc3d48c4f1d9e14e42a883c10142189c00a9045004d037e6278ecf003632840f485390aa20f0479787a901be0c6c31388c5208a0e5400a401b8a0e2484323801a81bf037c072c50711f1037e38e90b10a0e172447585d51636248c8158643067e248206dc0a109da13cc003401b87c2006c75f40d1836611aa067c1070615029e1ae80a6818b18a406240cd80a6069a05dc639024502d604e82e681671724592409f9f62411c0f48535187102768158f47085d026e6808006813318ec2c6911a812f2a5c04b85c91545025e0078a9f01060ef45524083812e3d1c0418a9c812f003c54f408386ee009455140818cbe1a4203cc07500f2020c59f407980f201d422080808107020403c8abb0142299403a862d0c961eac3848210810313cc5a3407980ea00742d680791c4a2cfa03cc075003a01e458a8081168e02845328e7700f22c5400e80a114ca07c481c89f8810316a46874079803a01d403c8529167d01e603a84f3168e02845328e7703d2020a00ec01d168e13cc03a401d968a02845328075081220c441a8079162a020427583d7165618ac3258f390f561ec43d487b50c12182c17b82f91d9e1c243c4868d1e321afc18a81e91b962cfc73f81f30aa227e439a80bb074a260428484f5168623ec07f90d90c2a0b1426785cb03420074633408380ea13ac595862b0c961ed435f9073010641b2040c08100ea13ac595862b0c961ed435f80970107020c59f4097808201d2041c0a114ca39fc73b905513f102060508a6500ea2604089808080f301e4836408189ea23ea03ccb451e5e1ea478c862700ea13d447d816b06fa0c8c2758b2b00f22ccc29285190ba63d046dd84d102be384203cc4eb18fe042482184c71b7a37a4219813f1aad01d60318f4700c62d0403a902b168901d62e38b4280c72cfc0318b47014201e447d8a6500ea26042848b3280eb020458a8e7f0c9e27e43d587b51d9e1afc6e981e900e902060de8717010501e60508b3f00c62d1c5908a6500f22c5473f864f13f21eac3da8ecf0d7e39dc57481e903e607b46e9864f0f6a1afc3d9868f0f561c243678831106a260430a8113022243641c381450afa067428486a50da6011c0b1817a80f301e40508b3f00c62d1c5328081010739fc4fc4081967e018c5a384410b7a19b441b8c2300f70dc4252828080f3018c5a3813b01422cfc2208a651cfe27e42e282db1cee07a43b1880504560144696407599422d0a031c4f70142018c03a88371cd2195c037407580c636445a285cd168101be276800680c713dc27688fb0a4a2cac55d812102762cac5998519026e379a030c3671719016e27a801b09e601664948932803713d402d801b00b2141c493405b8a52016c27a910906de13d402d84eb1232016432787a91d96241c86f88fc80b7016427a805b09520f5c32787ab09ea0ddc675804520ce17da02dc507002d016627a84eb122e18ac32487b50d7e006c4988059125a16542548d970bf619b415d89051fc623ea02cc4f50baa24ba00dc4f500361724497404581420052013c50b115d006e2e484f50a0e249200bc50b1169005600a802511c1005600d801709e6013446b88dd008a102446c8017152e013446e802718a618642928cf5002a31ac0288ff0809b167c712401791c640ac00b88dc808b005c27688e2804b172454b40178c8e238c00b88d504a63cbc3d58ecf152e32840f485c911c217d40124017802e238a021ca0306ce283a01fc0a114b500f655185071531009e2ea88df004e0ddc47140278cbe0e4a00bc37d152e005c012c5d511bd005e54b85c911c200443218017067e237200dc7f91155005e0078ee511bd003e2ea8a96801b0d7405685651db5002601b8025042900160f48c908007107c7d54001800203a40064001802e350c006800f1cb202346d380030002001472a80090992006c72e8479004e104472f8e5b09c612146e884b101f2067c01e85f318de03647274027803639740048da7002e350c01f800d000642b4040401b8012136c0064009801a00241ff83b9000a131a004c0051caa005c6a1800d001e39640018485091a396c72e84110dda0b5421686950a220a8a002c00d075e006c26483ff1f56001470f8ccb004e02740a5813705160022013c00d091a397400b8d430992106c72d80db08da369c01f800f1cb202340018dd1033e009c727829f1f11) (ReplayFast.packedGroup 6 0x5b45e38f5b0c1e105a0b6c0a1151605b40b7ca23179a434c597416d979a03141ea85c9179d03165df84c102da2f1c0b78ae7018a0c4c07b416f82da2f1c260814f1516142c62d89a882db130407b802314460d5416d8b2f0c9e1eac38e80231446328c0f482610fee09444d48c2902b22ed20b1c2f302c60c446c681e920e62f1a0b1c1b30e121cb4668415f979e17245e6414f8c9e1eac3849073029307a40a4414ba06e26a20a4cfb1165d051630d80cd197504462e090108053042c0144047808e0442098c047212504be023876e825b011c6574129808e15ca087c047072d042e0238570820f011c2b640f3808e1ada058c047016103ae0238688817f02fc76f825e80fb01f43bf40e98a26146457140d9940e3d7451540d3945e2a52065c1f119563602063c0c7035a06ac5b640c7920606bc48f408d8a16268a045ca99146639fc5f1408999721ee41388e3c80ff13ec03f810a810f098c013408395ae009a035c66108c20632023c08300d6011c3c58c24808f01ac02380890116021a041c06b008e02240458083010f3cbc3d5871d189a2102041c06b0f161724035804706fa020c79787ab0e3a031a041c06b0baa21f404186030c12192c3d5871d0ac6011c0458fcd1071020e046808b0b71011e023864f00d5011e0418047010e1eac05087890e3a032c61280d8810f021c63a8844810f02843d5871d0bfe025c2838812808f020c06987ab00d6094c38e8047104a20e4044808b06a1011e04387ab0e3a011c0508089011620341a8880e808f1eac38e85ff00f21ff402340878b9201ac12987ab0da2021c0458899100e346413c40d381061eac06984e50f12309438e80d981d22a5a069c0a10f56034c06c8a970f561c74074c5ff108103662e38ee510f9034e38e80a1019719e440c40c78112022c4228c4d10b5020e4278507109101f635d82d080d701ac050850710260224045882d0bfe209c39081e90d3241cc4428c2510ed01ae44b80a110e613b44358089011a025c03c85ff0e461abc28240478a161f9a011c0a100d6011c01182531e5e1eac7678e7f01ca2a5c0f485c912c617d42ea896080d7011c1298e7f18b6020c54b85070b92175401e83771529011e0238e7f01423d9404b4047814239fc04b850721c2298a01bc0a11cfe025a011ce7f0a1603a2004c023018e002409d8107008e008c03e85ad006e135c2d1859702aa130c89884bb0c8a3bfc0e08c1b01e616f467a8f8b08ce01ac1a18255087d00de09d84fa801304ec065807d22623bfc0838047004605542cb85ad0b460ba41be85e309f612ec07583550716131c13285ef0f76035c0048245045e00cc01b81c909b23d0c0b38eb9025a13740cb901b0f9a043c14e82c90e021bfc373874701a6351c37b8d3681a703643758c8d1b09002609d8eff0976131c3dd913104ca055411a80090eda076c00080330392076426a81671faa065c80d8cc71d720aa4069810f9b5e376409f8d4881a7035c08780d301b234c2087c2cd0e061bfc45086c70436371a075c1550fa9032e01180c782aa19b4790407d8046011c2cb85a305d219b462a816502aa04ec684807d06660cbc19b82450e1e002425d810e80fb04c401980210eaa146a011c0470b5a041c174813b004601f40b28ebf0f32031a03ec0470b5a04ec08380eb018e3afa011c2e907b609042d6805110560ba4094802304ce01f40fc823b025e0dc4065412f85720cea094c1f904b6021405f80eb05b1011e023812f207204a42fa80531dca08b410a4129808e04bc174866d027617e42fd90d10252448c2128f7a825f011c174824d210608a4623812986f64342023d03905d2011c12781d5049a088c094801f18ea0852094c2e9008e09340ea905f025e0ccc19a813b0252055412790390cda01dc63a85f90bf6002437a80f304ba20f4274412f85d2444a094c1d520720ba4623824d0446417c12785bb042a007c253404799660ba409d8047190e03bc2fd40478276014481c812905d20df47438d8b1ce20b1c3808747008e3922083c2e9027636442c98f330b560f5431e81d5025e04dc0a290ff027601440948107197e288a083c13b0252041c0288cbe828b014411381290292051465f89e68293014465f89ee828b01440948cbf11722792097c5931b2216ac0ea84391be104a60ee8186811f124c3c28f8b011d049e226808501c60632047c12705b6049c38b84bb19ea02b42e280910056124c669808f183e00e411084eb092602b42e2808f19a606fc1348cc3019212c47e8412789de124c2e280ad0e2e092c809879d19a502be22690cc811f1c9c14a402b89d613bc01580af011e191425d81270252051432b8c5520d20552094c129024e13bc01580af011e191425d80cd19b23bd41018d75113904a609384ef005602bc0478645097604a409781458406131a097c645019b03340aa4129824e13bc094865718aa413c0aa4129805602bc04786450976080c74c4127805608141158725024e124c2e2808f1f1e405404985ed1939049e01584ef097637ec0938129006200d40aa824104660fea094c129017e321c0aa41298c2e19147f5852709d20ccc0aa82410b09049e015808f0c8a138c88f8154805713bc275802a82370b6c122402b8976131c015811b04563e9a015c4930976049c32c84c7063204a422b8aaf0055)) (q (ReplayFast.packedGroup 6 0x3dd4611414782062fbc59e90d309ca2a6a081cb3d16ee0d9c00b8103146a054c05d410381762cf45bb81f115ae2fba046c0a115360bd404640c78b922fba05dc0a11535027e1af833c80772bbc0268af4802f028471c803b020636440a580bb0076005c4d7896d116a0bcc1b58855013d005e0a3814b002e031c05d803b17f636642768914829713dc01d40bb802e263201dc017131a02ec5ee89af0142025c327803b00f102ee83780a112b602ec0f48ca31ca102ee72890730a1602ec32787a91d9626c401189450056437c4d1410386b6005c4c681030a16052c4dc897f06ce005c0a789a30ab6149423581b3116a13e474a8005097a1ddc24b87d0829f040c285814b09da26e20a5c1030a1643844bf41038142025c00b807916da26bc1b3803b02c2193c48f84f717b9027e27689a2802f005c0a58e510c9e1eac3d486270e12040c0a78163145639fc5ea816f07c23b4c04f801c82df040c0a58e51029e28ac0b18e7f18ea2f520b6ca311cfe2f820b1c0a10206025a0a7c103029e057e5ed85c917b1053e0818875002e08841b885328207052c728864f0f661ac40a7815f1e820d7c1ce810282bf057c285855a829f015c0a58e510142058c306814b029e39420b1c9d700462a4a0afc0a11c72052c72880170056183402b814f9cfe177a0a5c4f7002e364400b84ed0cd639a46d68525029e057c3f4855b0295057e28585cd17ad053e2928889043a052e68080da802f005c05d80a1029635a471c414b92da051e2858aec8177051c67d8bd4811b3d9c5f740179ca213dc2768017011a2ec200bc0a10296005c52a8015024243cc53140178296149400b80bb022625b487a897e817713cc28a80051d1a248c1f6820d1d49005e00b85150c6213cc002850b12da048478f87071e32134c1f680ba829713cc0508097135e2bb448f82f3194e1c1c38890ef00e904be5d9804d1771040e4da85c906b502ee74689b2816b2fcc0118a38813b2d5c2e48b54801f17547da400582da10b405d80050142003c537815f121e06cc2358a5e801f0284007800502de2a02002c00f029e02742768005175206c2002c00f013a00140a780b516ba13b427b88670167028403b409d800a053c059809d0206343c0aa82411975040e05a8b58813b02d404e8005029e040c68784f7108e036a081c59b029d02d600780b5164602d41be80b3029e001431f84f7013a051441480da81670014059814f03d232440a540b5800a053c08181e9016a1534097814b89ee39a42cd822b0cae3e7c00f80da825f040c05a81f10176003c50b83670a16054c4ce41039f621c243968005029e0df405d863f09ee027448781451e56422406d40bb829e003c5cf80b301763aac17340bb90ca003c5cf8005029e153427b8e690cae036a002c14f02c63a345ac814f10c605d4002899b0142025c5fd8178800b053c2768863029e05d4050809705e6040c0b5886102c602cc21680bb0e12052c6c0800505cd02ee1b587130e5a1f04785894901760e0437d82a901ba1474097414b90c605d405080970206068c384871d1b1a28541ae814b00f1040e0ba886306d6058c0a783830e5a1cbc38486db0142025c1798c431e16085c081809905cd040e0a78d8d142a023c27b8103085905d6431815f121e06cc6cc851502da10b20b4c1b31b31058e0078b9f15ba053c0b6842d09ee243c87a8b22801f05a4007814f02c6028469f89d282db13b40a74169801e053c0b6817502c6013417384f7121e11f429b836d05e618bc79e8ba502421c4c44687090e3a439428f8d81194e1dfc25c81ed054a17540b44175801e05d44fa417989ee243a0bac17902c505b600785cd02ea05b40bccd3f029d05b6793814e801f058c007814f01423644528816d05ea2ad20b6c14f1b22028427b890f00122b1c135804d05ce0f3c52883110e0e3b2c276842d15b63f847d9400f814205b417385370196003a0b6c14f009a058e2e6817482bf13dc0a740b3816602840af802502e902ce059817882bf198432c8c53029d02ce2e28163016628145af8f6705ea2c3a059c659029e19840598c5302e902ce2e2815f03e20b0417680b282c7058c330816d0bc6053c746842e82f31704173416f9d1a053a0b6c17500d2053c746800907ba243a0b1c14f1a1e166c21a814f1b2205d20a7c0b51736193c3da86bf0142053c0ba81630b8a17241a08ba103d2142c4cf80ad1ba620145af41638046057e2e48a18829f2e6c0118a131736110432787a90f560284015842d0c560d040f4814f1742142c61d899e829f1e24767854d03a2335c29c82f107824114031850b12f5052e1b386008293118c10a40898a6e14f46054013997202240098d7e8283142c04b40e79ab237cc0a08e34819b039c04b40c581ee03145b38bc6818b0334260864f0f561c240508a8b01ee031416f814b02921fda062cbcf177e028454580c516d203342608e7703d203dc298850b05761fdc4d440cd89ee053c31f80c50142153407b887109e612ac00386590c36196c06681551a06327c3f5414f977e2b9c0628b6906d60284545814f0df640b4656414f818a2da407b87c10f8a1c2435f90711bfe26a207bc0f7029e05bc5e3414f829e05b448d8a2302be028454580c516d236445df816315cd05b627b814f8982053c07b40c5977e4454062866b06ae) (ReplayFast.packedGroup 6 0x341c1fc8c10811313cc04680890b7a0f5c26386130c3a3d14608408d89ea023411584eb0cb20f5c11e408d8b8a02842e080a70b7a170405d40898b8a16f42e0859d0112023405dc0231f7e008c0078412811b023438d40a7814e2a5c5238a43182627fa053c5c50b7a0236524801d0b9a28f2045cc091f062fd2044c59d0b7a170427980a109820224045808d152e171c01e408d85ea023435a8c0a811b0bd42e38f671819022e2de8b550b8e2d5a044c5c50cb213cc05084eb1016022450784f500ed02262e284f30b3a130432e8323081213ac5088635147e02844ef85c101120f5c1be808b09ea01645018f2b208a1caa045c5c509e6010a043c051190e03bc0884083850e12147794011802201be05083e11db2007404b846900f101166fd85ae802300441298e19002e3cbc3d585070e3a01e48818f4a803b141c00bc08b09ee03ac022801d002e2b2c4818b63014229cc1798045003a005c5658b6d08fe2c4a026c2190009005e04580171d1a013461e85cd07e9013621b8f6c808b022c02280a11d1a43ac0268bdf152a2cdc17a806f01a633145f3406f808a022c335806f002d013604580450c7e3ccc875866b0142005c2e68be315322cec026806f865640d2026c3df1465011600e808b0c7e3ccc5ba80450b9a2dc2022c01d1096022c02281fb16dd0116045854d0142013400b401d8142007201dc189069a0a4200ec03b003a29540458d910089013627b804c808b009454c403b807604ec045801d0142025c276806e8077007401d804480df00740508015152205a200ec01d007713dc045401d810e01bc01d8083003a06cc04582f30c660dac46d8855042e13b404c8bb2810f01bc01d808b1d5a029a037c083003a06cc04381f1028a408c046806f01be2bd2037c54d061a005c045837d0076013673484f30cae35bc037403b810e020c01d801d036607c4811804d028a2cec046c08b1b222ae2026c01d010e037c01dc083003a021c135808b00760bcc1b5885509da03dc2e6812e80770234045803b0b9a2bc200ec01d01162f54026815e803b021c0f880bb17b612641608aed05da007205dc087010607c4186808b002e05ac03c80cd05ea1c1c76587111a22364405d8aec814f0234577408781b2005c047837d002e03641ae8c9b010e022c07e80a7028e020c09181b320462ca20a3c08301fa023409181b30a2a11ac0a581470009052e279808a828f022c0a38d911675051e1d885530ee903f60418123036603f40f4814515c211ac55c414585e60dac38540fd802e03641ae837d01f9048e06c808306fa005c5d8812315da0c0c17989490e261b6c384872f20e1048e043837d002e03641ae8c9b01160514053c1e906ba13cc06d865902aa029c0914145811618fc1be801701b20d7464d808709e6051406d40fd815a092c3fb40d986fa28ac06c80eb143a11ac4fb40eb89da022a043c0830a9a0234045814713d228ac179836b10aa13b450e4083810e231c49280eb03e2020a075c9250116248402685c9124d021e00b835d010d023604680eb01fa17345ef40fd81d6022c734865709ee21e406d808a81d738942d2808a811b02345f18889011607ec61e408d9b22022e04680eb0046022c81580eb02ae052c12b808d01fa2dbc0508c311525052e045902b166903ae00b80eb02c2052c3fe8b348297005c075808d0c9e1eac384808b0296028404680fd14e6058e870809682c3005c075815719ca0232075c9f701fa281c0468c150c9e1ed435f8fe301ba1fec3d48ecb191e065404585e3053e055c2ed80ea82af05840ab808d02da12b20b0d02b0115055e07e80a116e6005c1ae8b3904c62a5a0a5c39b1f61051e3fe80168117005c04587fd0296022c046864f0f561e24767801701422a5c0a381fd1525052e00b808b011a193c3d587891d9e189c0a58bed03a22f8a0a5c08d01fa005c045864f0f6a1afc0a58b130b922f8482a8e768297023400b814b0115031e7d881e90019022e0458157018e0584518808d0c9e1eac7678a2d19ae0f0429c87a91da627dc313904682c3023473f85c917c1031e68c808b011a193c3d5870902ae3ec406341578116053e0508024828f0394549408b8116028454c408b811a0c340458d19011a193c3d587091f622cea081cf2f0f6a1afc3d48ecb0f561c740da8c31182a323c7f1819b054a03742408d6281fb028407e810315262cd40a3808d002e052e7978ca30f5607a438e800c828f03f40818a2d01fa02840818a93166a0bd4046801706ae2f8479787ab0e3a400c2e4835f1bb62f8a081c08d0046040c515864f0f621a3400b8147112a13d42778a33000a055c16e41478142231c0048a330b9228c2081c01705b6040c75a80a11fb20232081c08d0c9e1eac767810303d2328c6508b3882070b6c3fb801681fb040c04680fd20e607a46518c751675040e07e80a120562a6207ec08d014241cc0f480c719460092063c5c9167102ee319836d068e43bc7a580fd065102360638bf1011a40ac5f2408d967a005c0818af7028e2ddc0468a3506c202ea046c08d1679051e59e810315ee0db40638bf10b7a005c3368ed717de14e40a38a352162175438f84c11b2e01a42ab8a9a828f19b42de83570cc602b441582e31eea10ac12090388207031c5f885bd002e040c1ab866d0cc6051c51a80ad05c6))) (q (q (ReplayFast.packedGroup 6 0x5a007c00f002d004600c811f001a193c3da86bf0f561c743688017001e023c01080110046141c865801b16f2222c5fb8a370b9602d40f7834f04ae0f3410f82768023005c007802103d213bc08f800d006e0044115801900520f441f1864f0f6a1afc2cb91212036022404282490576141c8658fe316f1003e007811f001a016a011c0a100f5003e00880230456003c32787a90066187c67b80168067047c0068011045618ac264800f0c9e1ea478c80170daa12d426783e70b11008e08f864f0f523b2c00c800d0072132401b80291f5600141f68ea5023e1324029400f8022189432286430046003c08f80370c9e1ea47658019001a143c79280390022193c3d48f190f621a1400283ed0aea134c10b811d0675008e08f800d00460312007c0370022190c01483c1023e193c3d48ecb0f621a0c0028019001a003c2488ebd0071003e02a8033001e16f401b80110c8a00a41e884550c86183c08f80050142003480a8071000e078c752848304860fb4132805d180a2d2412c8e6e80e3003c2de901500aa00dc008864500520f4422a86430c1e0a5c16b805d87c6047c01b80110646001400c80a1001a001c74281e31d4a3abc09d80e118d6053402e83ed1b7638b46f38131170606a45f940558022191408f8053801a1b52019c019001a047c01b801100520f4422a86430c8a193c3d48ecb0066031401ccb83014a2fca019c0370022191408f8005001a3a9c1f680238baa2f22007c0110c86047c006800f004500be08f800d041500a674c8037002e047c00680190c9e1ea476587ab0e3a00a42838075011a2de2014c11f0c9e1ea476580190142003453b8a892222299a010c64f0f561c240508020804700342098c048037006432787b50d7e1ec4346800d1486022c5c24019804601bc00d80a1001a002444a8018804701bc00e800d17ee17245fa4021803a033200dc01706fa244200cc92b003624da006c0770882193c3d5870900323ec40f4871d0046031c00680210c9e1eac7678551078201dc3d486272089008600b85090c9e1ea476587ab0e3a008c29c8537139208ac08d808d13290066011864f0f5601dc01080171d9e006403b8f8b0046110432787ab00421ea42e284c72052341c3098621097e02ac01c802b002e14244be822319ed00862e2835d015a3e2c5ad8d0700660f043f581e90aa900661e08cd70fc900360068021006600dc32787ab1d9e008c2e28019078231ac66b8717136900360388017006e001403b84410c9e1ec434187ab1d9e008c01483c100aa335c2aa805300561054017807703e600dc00284410046003459883ed169e0b9480f85b30fc90036111830703d2193c3d5871d0e121ea400682ff00fe079c29a8611014626ac0ac809f104101fe111832304a230a43bf80fb02b226ac1f4810f0001014e01b80050046193c3d886830b8a3e2c01c841909224052014c0230b8a00a402981f7003100a6011807f015a059c01184410646193c3d5870900ee00dc00280510126005c0148ff7029a161a014c441006e014401180ab0c9e1eac00280770e123b3c19185c504d6029c11d800100ca074c0548e671b56399470283c3078a0a6c07d8028815301940a882a10566335c3748ae9078a1b9c0858fe505fe057407c814d1b81029e12382230031024e13e8237048600047248e9f1b7a384c738806503a607cc1e180fb054200a203fc0230b8a3e2c6834019a052006203bc4410c9e1eac76780a101ca07a43c48a97004614e466b83c117fe01dc00b864f0f523b2c284802b00fe255203dc507012d01de0508023088200941aa85c505b6024c03d8dda804701dc05380230152028400488cf147622544a640a981420d64011c07704a6193c3d58ecf194207a43df80a70012008c306889500362322053c0b70c9e1eac76787a90142029c01e8627015214e466b83c1208a2802054c0b71496029e053814f00ee094c32787ab0e123ec40f980b705fe1c7476787a90646189c05485c901761c6a053c0b7014d02ee115800102a230a43bf80fb021d02de32787ab20ce053c32787ab20ce03b2046c1b5191e13f400b407780ee02340508025804a00f203bce7f00ee007450440b5857e0d8a054c53b0752411a051c62b09c101de04680a300ee029e2e489fe80ef023432787ab01461c2405090e10b92025c3ff80770199028e51e90e11401023601180a106ee02344e7816313a102362a680170a0e01e460980b48113028c2a4407f92a644444ac407783da040a02dc5071779015e4d3896b1ec6250a020c0170a0e2d9201bc4f30082016c01b84eb002e015c283807916021ab45e2405788823cbc3d48f190a0e2ef47d18af8806f13d41eb84c7097e188430e8619014e3e2c0448d07002e13ac814808d00ee015c054864f0f561c24279866f0cc6141c01b807f0ed60a0c80c40a987ae022481484eb095202dc0548f070ce102a626380190c2612aa053c4eb07ae0224046864f0f561c74384801d2052028404b80cd00f207a42638f8b001a184c30e86211a0e02a400c822303ce3d641a4834480ef0284086807680ff02841eb84eb019a07a400c807f0156431a01bc0170a0e177c01b860c811b02342798e50811b13cc275808d0b5a14942b5408d89e60f5c0449029011a02a426380190c261874111830f18210236279808907ae) (ReplayFast.packedGroup 6 0xf0400184f7005e00ec021803f155a2a340548121026e3782021c043160e271c3658bca808704546f5811312ed00ee04b8aff022a2fda01ccdb9015e0392017c00d001600bc32884f300d2008c0028e8d1f5613141e0800306fa00cc16980ab19fe3a8c0228e451f8e02a402b8958806705040898db91b6a37ac055866700c500be006800909e601a400283c100060df46de802f0072044c019809680730b4c019c0ab1d6100be00989c712ee04544b1401382260502005c00d000a0f8400184f709e601a400a8e8d0782442400588bb1ec622b2005c50b022a23b2002c017001a001401784f709e6002c1aa80030486090402884c7097e059c009816522621902009c051209e20040198013056a1902019c507128d00be00684f7000a002c12180030cd6413c1d0400b801a001400184f300d213dc01180170b5616940198199098e0a641a486190016342400680231dde13dc00d800d09ee000c27985ab033200bc579850d096100be00684f7004e13cc03480150b5619ac001819918aa16940ff8165057608e41b2802e80670034002859b09e6008c106804c800b00cc0064003801a001400180338cd616d432a4005801a19ac1ab84f309ee43dc00285d7010a04247db4005801a19ac87b86511e66001476a800306ae13cc0198039007612c422f9035019207fc1328399047208fc29f403b801a00cc01184f30006166c328800500d201341dd84028073003400184f3053100ce00686511e66001400184f309ee008c14c80b2805f23bc47988c3006609d2002c0030c32131a001c00d06ae13cc27b866b0006224487b858b02a9000e00684f30006332427b866b21ee162c22d80231f560082001c00d0ca23db4006855f0b36008c328865906ae329426284f300d213dc33590f70166162c09b8003002a001401c82db047201ac1c6802f007624e42e68934807707c446885cd119900ce46181f111dd00be720802991ea17344784005801a19641ab855f0ca213143358ecd0089000e006802309ee0d5c3358659194a02cc09b84f321ee162c22d855f0b36000c32884c500d200bc6848029219a11840198d311a66353c06a8471000a01e402281f7019e080a002c00d01f219440f48039071a08e45e98001025206741538325000a02c201cc00d0cd63f5c17d4033801a19ac0aa8faf1da900be00684f3004634d40178ddf017602d46f08de51bd2166c052402f9a6a37a4014c00d09e6008c2cd800300ee116c86640258132003200dc519003500860128ea68037144c48b40198b360032008c5ab0019003e054851901cd003608f806f001a003c05080110052008c029805d0072025c03a90df0a2a1f043e1871d0dc218147e6400fa0ea0232006c02900420c34007800d00f6172400d400d801a01fc00b908501150046037801100321714186803b004300a402d401980fe0064008800d03e20bd40304019805201bc008816b0046010c0178021003200cc033846b0712437c03e80d1035203743e087090e3a3ec417f8821009603ec01b8117019a1af45a9401180b20284046801080b3028401c802900a60d9c011805d001a019c04b850708d60e247d9803701ba06a415e87c1019a001407987890256111c0444029802e0164283809d005101c62928eae80b301642de8597188d01660388059001201c202cc059112a01ba044c20f001d01e66a08dcf027e369203bc0b71a2d00f601e8055867202dc7528e0d0a063a82012c0d31aad008e2768055014205c43ef84ed001a009400e802280c333140074023812e008c0194055811e01ba015cd871c1e05cc6dc40258fbe028401284ed0976131c1e0801d001a025c8078078804b13b40158055004a00cc25d84c7078213bc02c800d001e14e40498089005e3cac66d872c80ab13b403740258056009400e8032804b0284012800d03e2003425d84c70782370c03b403d81c63aa200dc01b00c2028402a8153007903966f2813d1c55038e75785031c1d03860628bf3154e24d45c1851505e6048483040d99f720de425840d3816e3ac2002c3e9000903361f58004818f102c00240bf892a001205dc40d000902de2078004816b104400240ab892e0012054c3ed0009018e0808062814f00dc07840a5890a20ea051c0e3017d00260508008813f0ff4002408d813a00f4135808d00dd02762e4800e81132254044409386be010c1ab8dda811b01ec0084023822a008a045c50700650226004805880f716fc03d803b807601fe00e8078807702b4047835d0a8e025c02e8367071211ac86f82bb03461f0438e803a80f70b8402dc01d00b500360068e6280ef003404e4059801a0162030c00d00c1010e006804280eb00345584071801a3042037c00d1ca1018e0068bc480bb0034547405b801a2e0202ac00d1719014e0068a7c807300345364033801a28fa017c00d141d00a60068c02804700345804021801a280a00dc00d16ad00660068a28802300344ef400f801a0074600400d801a01bc2ef801d006e006408f800d001e02845bc80971c1230c4031400f823e193c3d5871d0e120064050800d0022003c53b80c71415003e008800f0a1e077a008c11f001a27ec0478525001f047c0068017001e141c5fa400f823e003400b80110c9e1eac38e80a1001e141c03d90cb17e60bd41a784ff18b1003e007808f005e)) (q (ReplayFast.packedGroup 6 0x21c00040058002004c7818011002a385c2b4804f005600147d340158b820002008cdcb0001002e0348dcc800700047a38023018a00740014005845e02f42c54003800240ac2e68bc2800300fc0508023006e00ac00080150006001401e80290016023c062893d009624b429580ab01be22ec00490351199002e014800b0b9a24e2005c00b0022173449840118a6e032c00885cd1239004629585150b9a22fc6798f23103a2342002c003000200ac01f800b000a00a2005c04b0b9a0132002c36b00b5000e050802b0002005401180110006246447780531256145402140038022000c050802b0002005401b8023007e0014496891711da14dc05480cb00162322002c03700460014717852d1d65001662f82131d4e023474b4003804600ac000809d006a006a000c02b007e000404e8003005e008c01b802b00ce101402b816b006a0014028844d00d6011c74e40058f9a199475c4003805602740118035006e01f40398613002e029c75c87cd0a2601d2000c0370046000400b8525000a38b428c80e91c5e01041b580110006388a002c023005600dc6848001070a005c29280510092359c6c98de702ee06140024049804600ac6848001002e149401f8037044e04f46de8dbb002208ec05282b700060262000c0011bd238bc09e8dbc800300bc011803f005600dc684822700a208ec1218241000235e4024805900c201747108d7300be3872030c02b006e01446b38dd900be373a02ec02f08e204f46d98191004600ac01b82270b1636bc6d280a50f3201b409640599bc2389c09e8db4809301940638de11c4e360c7408e430322012414d827318ca02fc0ad400b80ba00442df800a807f00dc01f404385e60dac7918cf304da0c9a01fc0610032010c32f865d007e008c0158059015a0a1c175808b19a50166015802300c20064021865f0cba020405080590232020c03e806901263dc410a824f024e1a1a02cc02b0046018400c80430cba02047268079010a01bc04f803900b20abc60c858280f3018400c80430cba3934015865f010202f479f812700fe01be030801900861974050824d049e08940a4406981ea016201fc03f00320204037802f0112008c0158eef1c5e01a4759406f815600ac02b806f1c5d00fe01580191b7a006401b80a1012e0184021803f11da044c4b78de9027e355c0288078807f006401f807b00b7016c74b403f803200fc05080970046044c00b8525015e048428c8de6815f028404b8041177a26941b587791d2e287c04e8716807f008c0408aff12622f0c01f812100b63772052c0511ab60904121823b1b4a36bc2db8000808f031c6f08d831d4a3a9c0ce80d50e9e11cc11d86a1008e0002035ce8f018e3a4200dc01700d6006c74a403f807e0dac57f409d8f3200ca04cc06d0001024e03080191ead000e00180d8811f000c070400da0820032046c0030395022e001824a8113000c2f54081877a003203fc003010101f6001823080f7000c144407980060ab203bc1fb001901d6001831680e73ccc006407180063f9a037c003026901ae00188e480d3000c480406780063f12031c63f0019018631d800c80bb19a400640418006010202dc00306e9016600182ee80af000c0e140538006241a026c0031219012e0018908808b000c5c140438caa003201fc00316fd00f6329800c8077144c5de40398006164201ac0030a4500ce00181c6805f003427b8023002e00bc00d8070805f00bc8668023000600340198e2b005e00dc67f813b026604dc0168035020a0c2431f86231f8a0ffc010854101b500ce0178d53028636e2017c02f006603946dc4033801a13b4006813b19fe13cc0fc813701b61694758402f800604ec4c5402b89ee0032013cd910019004e2d2800c801700341de81391d4d002632c815519fe01441c280ef0bcd001628c85131349000e0068005000613cc27b802300163eac004805108ba004c09284571e363dac01e801680271ce40064009801a19ac00483551d9a0cac006400b9d1a0032004c00d000a13dc00483850046106c06b8155098a000c279806906fa002c22d83e10332114464e81bb1a1200540098651008a009c69c8d9b1b92389c70e8d731c520c7c07c879f060a0eac34a81eb020d009e68480271a6634c43038d34804f0c7c1b480730d2e1d1c0138d5b0f1e3dac6ca40278e7e1d0c7b58d6c802736f46448d571c5e37a4359840680170f640064009801a000c279806909ee002c00980091b2200ec46889dd0226253a004c00d09ee002446885ab1bd90026006800309e601a4011800913e6289c51e89dd0d96253a009c00d00163a34009800d000613dc18d800d000a13cc27b8023004e173451c4027815604dc01c4013801a002c746800309ee00ec18d802b022617344a5400b801a00141e0800309e601a427b8023001618fc68790eb09563644782803b002600bc00a8027201e4422009c03300260c7201dc00d004613cc0028e8d1f5613dc6dc8c611b6a02cc05b81f91a6500ce4e38963201e261a017c00d21d6343c01184f3000a3a347d583c1000601a41be802b006600bc05582d2805f0034875800309ee008c67f8db91c8a02cc08981f10fdd00ae0068005000613cc03484f70046025c0558cff007202cc63f802b0fc5002e00283e1001a002c00484f300d2008c0028e8d1f56) (q (ReplayFast.packedGroup 3 0xdc0008027000a002c01780030a9a000403180a10956149400380170122007c0168031012a07e420080548017000430c865702aa028c2eb800c800b000c2a6800101421244004800508b6327400340058002124400480030a9a028414c80068007047c01b800312321f6c495851500020284292809a8007000c0008063014212ac2928017000a001c68085190075001600f802d006202e406080c303f221b42008cdf0066003a001c0c517e6011449a80d116910006011802b026e00dc0008f47005600040028207002640ac00880030042046400540038002001410380030992004c81580ff080a00e41264011800a) (ReplayFast.packedGroup 2 0x158001000608ac00c800521060554038800100c60cec19e8f850bc23aea002c037000602040058005092203bc25880c300020284011802b0012001a002c0030056008c002400b9e0608cc0124005800202840fc800b00ee001a001c0230056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31473 : (runProg 6 (evenMask 217) (s31473,get4 s31473 0) p31473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h55 h63 h64 h74 h79 h84 h92 h93 h102 h106 h108 h109 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4228 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z899,(R Z5232 u93 93),Z899,Z899⟩,⟨Z1814,(R (R Z5848 u112 112) u117 117),Z1814,Z1814⟩,⟨Z2930,(R (R Z7322 u28 28) u92 92),Z2930,Z2930⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4633 u109 109) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,Z5358,Z1108,Z1108⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6212,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3325,(R (R Z7690 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4829,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5492 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2304 46),(R (R Z6560 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3546⟩,⟨⟨Z686,(R (R Z4972 u93 93) u112 112),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5636 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u119 119),Z6985,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4342 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z5279,Z943,Z943⟩,⟨(R u108 Z1849 108),Z5976,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2963 121),(R (R Z7434 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4709 u117 117),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1141 7),(R (R Z5399 u112 112) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),Z6296,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3372,(R (R Z7748 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4877 u109 109),Z503,Z503⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z5525 u93 93) u112 112),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨Z2423,Z6664,Z2423,Z2423⟩,Z3594⟩,⟨⟨(R u7 Z725 7),Z4999,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u92 92),(R (R Z5689 u112 112) u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2704,(R Z7083 u74 74),Z2704,Z2704⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4407 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1012 84),Z5298,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1871,Z6052,Z1871,Z1871⟩,⟨(R u121 Z3058 121),(R (R Z7522 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4768,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R (R Z5427 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z6380,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424⟩,⟨⟨Z551,(R Z4923 u93 93),Z551,Z551⟩,⟨(R Z1391 u92 92),(R (R Z5567 u93 93) u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2535 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R (R Z806 u79 79) u112 112),(R Z5039 u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1712,(R (R Z5798 u112 112) u117 117),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7178 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4485 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5331 u93 93),Z1049,Z1049⟩,⟨(R u102 Z1969 102),(R (R (R Z6132 u28 28) u74 74) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z3208 126),Z7612,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4796,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5473 u109 109),Z1222,Z1222⟩,⟨(R u108 Z2223 108),Z6468,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3472⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1554,Z5595,Z1554,Z1554⟩,⟨Z2602,Z6903,Z2602,Z2602⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R Z5208 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5824 u109 109) u117 117),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u55 Z2848 55),(R (R Z7250 u28 28) u92 92),(R u55 Z2848 55),(R u55 Z2848 55)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5240 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R Z5857 u117 117),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z7340,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,Z5384,Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6240,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3331,Z7705,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),Z4833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5499 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6580,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3564⟩,⟨⟨(R Z702 u110 110),Z4979,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,(R Z5643 u117 117),Z1634,Z1634⟩,⟨(R Z2665 u119 119),(R (R Z6998 u28 28) u92 92),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4376 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5283,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1853 108),(R (R Z5992 u28 28) u92 92),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3020 57),(R (R Z7447 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4734,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5405,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u102 Z2068 102),(R (R Z6312 u28 28) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3378,(R (R Z7754 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z517,(R Z4881 u109 109),Z517,Z517⟩,⟨(R Z1364 u28 28),(R (R Z5551 u93 93) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R Z6704 u52 52),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3613⟩,⟨⟨Z768,Z5024,Z768,Z768⟩,⟨(R u1 Z1668 1),(R Z5698 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2709,(R Z7107 u74 74),Z2709,Z2709⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4439 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),Z5304,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1894 u38 38),Z6068,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7529 u28 28) u52 52) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4777 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u20 20),Z5434,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,Z3430⟩,⟨⟨Z577,Z4931,Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5572 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨Z811,(R Z5047 u117 117),Z811,Z811⟩,⟨(R Z1736 u42 42),(R Z5803 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 (R u55 Z2827 55) 63),(R (R Z7192 u28 28) u92 92),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4594 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5335 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6152 u74 74),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3301 126),(R (R Z7645 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4801,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),(R Z5477 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2241,(R Z6488 u52 52),Z2241,Z2241⟩,Z3500⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4954,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1559,Z5620,Z1559,Z1559⟩,⟨(R Z2612 u122 122),Z6910,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3722⟩,⟨⟨Z864,(R Z5214 u109 109),Z864,Z864⟩,⟨Z1767,(R Z5829 u109 109),Z1767,Z1767⟩,⟨Z2916,(R (R (R Z7255 u28 28) u52 52) u92 92),Z2916,Z2916⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4261,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z5249,Z908,Z908⟩,⟨Z1831,(R Z5864 u117 117),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R (R Z7359 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R Z5390 u109 109) u112 112),Z1126,Z1126⟩,⟨Z2030,(R (R Z6256 u28 28) u92 92),Z2030,Z2030⟩,⟨Z3339,(R (R Z7734 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z446,(R Z4842 u112 112),Z446,Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5512 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6608,Z2402,Z2402⟩,Z3572⟩,⟨⟨(R u7 Z710 7),Z4985,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R Z5673 u112 112),Z1642,Z1642⟩,⟨(R u84 Z2696 84),(R Z7020 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4393 u93 93) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R (R Z5288 u109 109) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1858 108),Z6012,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7458,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4739,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1163 71),(R Z5413 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u112 112),Z6332,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3385,(R (R (R Z7761 u28 28) u52 52) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z540 u79 79),(R Z4886 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1381,(R (R Z5555 u93 93) u117 117),Z1381,Z1381⟩,⟨(R u46 Z2469 46),(R (R Z6721 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3619⟩,⟨⟨Z775,(R Z5030 u109 109),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R Z5789 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2713,(R (R (R Z7128 u28 28) u74 74) u92 92),Z2713,Z2713⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5315,Z1023,Z1023⟩,⟨(R u102 Z1951 102),Z6092,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u108 Z3105 108),Z7581,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z336 7),Z4781,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z5438,Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z6428,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3443⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4937,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1473 u61 61),(R Z5578 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6842 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u1 Z823 1),Z5195,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5809,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u63 (R u55 Z2833 55) 63),(R (R Z7217 u28 28) u92 92),(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4604,Z141,Z141⟩,⟨Z1082,Z5343,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6180,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z368 71),Z4808,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5483 u109 109),Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z6512,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3517⟩,⟨⟨(R u46 Z656 46),Z4960,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1584,(R Z5627 u109 109),Z1584,Z1584⟩,⟨(R u55 Z2631 55),Z6925,(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z3752⟩,⟨⟨Z882,(R Z5218 u117 117),Z882,Z882⟩,⟨Z1787,(R Z5835 u109 109),Z1787,Z1787⟩,⟨Z2922,Z7273,Z2922,Z2922⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4291,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,(R Z5254 u117 117),Z928,Z928⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5960 u74 74),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2959 121),Z7377,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,(R Z4679 u117 117),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5394 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z6272,Z2048,Z2048⟩,⟨Z3353,(R (R Z7741 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z464 u42 42),Z4870,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5516 u93 93),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u63 Z2413 63),Z6636,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3579⟩,⟨⟨(R u7 Z719 7),(R Z4994 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u92 92),(R Z5684 u109 109),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2700,(R Z7061 u74 74),Z2700,Z2700⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4399 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1003 84),(R Z5293 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1862 108),Z6036,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3034 57),Z7494,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4745,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1177 u119 119),(R (R Z5423 u93 93) u109 109),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u57 Z2099 57),Z6360,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7834,Z3412,Z3412⟩⟩,⟨⟨(R Z545 u79 79),Z4891,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1387,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1387,Z1387⟩,⟨(R u57 Z2512 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩,⟨⟨Z783,(R Z5034 u109 109),Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5793 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7132 u28 28) u74 74) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4456 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨(R u102 Z1960 102),(R Z6116 u74 74),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z3197 126),(R (R Z7591 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4790,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R Z5446 u109 109),Z1217,Z1217⟩,⟨(R u108 Z2219 108),Z6452,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3449⟩,⟨⟨Z609,Z4943,Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z5590 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R Z5201 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),(R (R (R Z5819 u109 109) u112 112) u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u55 Z2838 55),(R (R Z7238 u28 28) u92 92),(R u55 Z2838 55),(R u55 Z2838 55)⟩,Z4026⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4628 u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5347,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z6196 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,Z7675,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4818 u93 93) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5488 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2288 108),(R (R Z6536 u28 28) u92 92),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3524⟩,⟨⟨(R u46 Z665 46),(R Z4966 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5632 u112 112),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2643,(R (R Z6949 u28 28) u92 92),Z2643,Z2643⟩,Z3763⟩,⟨⟨(R u84 Z892 84),(R (R Z5228 u93 93) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z5841 u112 112),Z1794,Z1794⟩,⟨(R Z2926 u119 119),(R (R Z7297 u28 28) u92 92),(R Z2926 u119 119),(R Z2926 u119 119)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4231,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R Z5233 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1815,(R Z5850 u112 112),Z1815,Z1815⟩,⟨(R u57 Z2939 57),Z7325,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4634 u109 109) u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1110,Z5360,Z1110,Z1110⟩,⟨(R u71 Z2007 71),Z6216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,(R (R Z7692 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4830 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2310,Z2310⟩,Z3547⟩,⟨⟨Z692,(R Z4973 u93 93),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u119 119),(R (R Z6994 u28 28) u92 92),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4344 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z5280,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7444 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4716 u117 117),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1143 7),(R Z5400 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6300,Z2055,Z2055⟩,⟨Z3373,(R (R Z7749 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z512,(R Z4878 u109 109),Z512,Z512⟩,⟨Z1341,(R Z5527 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6668 u52 52),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3595⟩,⟨⟨Z758,(R Z5021 u109 109),Z758,Z758⟩,⟨Z1659,(R Z5690 u112 112),Z1659,Z1659⟩,⟨(R u84 Z2705 84),(R Z7084 u74 74),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4408 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1015 84),(R Z5299 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R (R Z7524 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4769,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5428 u93 93),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6384,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425⟩,⟨⟨Z557,Z4928,Z557,Z557⟩,⟨(R Z1392 u92 92),(R (R (R Z5568 u93 93) u112 112) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2541 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R (R Z807 u79 79) u112 112),(R Z5040 u112 112),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨Z1715,(R Z5799 u112 112),Z1715,Z1715⟩,⟨(R u126 Z2816 126),Z7179,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4486 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5332 u93 93) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6136 u74 74),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7616 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4797,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R Z5474 u112 112),Z1223,Z1223⟩,⟨(R u108 Z2224 108),Z6472,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3475⟩,⟨⟨Z625,Z4949,Z625,Z625⟩,⟨Z1555,(R Z5617 u109 109),Z1555,Z1555⟩,⟨(R Z2607 u122 122),Z6905,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3716⟩,⟨⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5825 u109 109),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2878,(R (R Z7251 u28 28) u92 92),Z2878,Z2878⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4248,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z905 84),Z5241,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,(R Z5858 u117 117),Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R (R Z7353 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4649 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,Z5385,Z1123,Z1123⟩,⟨(R u71 Z2018 71),Z6244,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z7712,Z3333,Z3333⟩⟩,⟨⟨(R Z436 u74 74),(R Z4834 u117 117),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1282 u93 93),Z5501,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6584,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3566⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4982,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1635,(R Z5647 u117 117),Z1635,Z1635⟩,⟨Z2693,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2693,Z2693⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4390 u93 93) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z5285 u109 109) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R u57 Z3021 57),(R (R Z7448 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4735,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5408 u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u102 Z2069 102),Z6316,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3380,(R (R Z7756 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z519,(R Z4883 u112 112),Z519,Z519⟩,⟨(R Z1365 u28 28),(R (R Z5552 u93 93) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6717,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3614⟩,⟨⟨Z770,(R Z5025 u117 117),Z770,Z770⟩,⟨(R u1 Z1672 1),Z5699,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2710 84),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4440 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5307 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1895 u38 38),Z6076,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7568 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4778,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1205 u20 20),(R Z5435 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,(R (R Z6412 u28 28) u92 92),Z2204,Z2204⟩,Z3433⟩,⟨⟨(R u108 Z579 108),Z4932,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5573 u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R (R Z6839 u28 28) u92 92),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5804,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u55 Z2828 55),Z7203,(R u55 Z2828 55),(R u55 Z2828 55)⟩,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4595 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5337 u93 93),Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6160 u74 74),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z3303 126),(R (R Z7646 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4805 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),Z5479,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6496 u28 28) u92 92),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3501⟩,⟨⟨Z652,Z4957,Z652,Z652⟩,⟨(R u63 Z1560 63),(R Z5621 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,Z3735⟩,⟨⟨Z869,(R Z5215 u112 112),Z869,Z869⟩,⟨Z1770,(R Z5830 u109 109),Z1770,Z1770⟩,⟨Z2917,Z7262,Z2917,Z2917⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R Z5250 u109 109),Z910,Z910⟩,⟨(R (R Z1839 u44 44) u52 52),Z5866,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4662 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5391 u109 109),Z1127,Z1127⟩,⟨Z2035,Z6260,Z2035,Z2035⟩,⟨Z3341,(R (R Z7735 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z452,Z4846,Z452,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5513 u93 93) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),Z6612,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3574⟩,⟨⟨(R u7 Z713 7),Z4986,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R (R Z5680 u109 109) u112 112),Z1646,Z1646⟩,⟨Z2697,(R (R (R Z7043 u28 28) u74 74) u92 92),Z2697,Z2697⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4394 u93 93) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R Z5289 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1859 108),Z6020,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7459 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4742,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5418 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨Z3386,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R Z541 u79 79),(R Z4887 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1384,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1384,Z1384⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z6738 u28 28) u74 74) u92 92),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3620⟩,⟨⟨Z777,(R Z5031 u109 109),Z777,Z777⟩,⟨(R u65 Z1694 65),(R Z5790 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u55 Z2731 55),(R (R (R Z7129 u28 28) u74 74) u92 92),(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5318,Z1025,Z1025⟩,⟨(R u102 Z1954 102),(R Z6104 u74 74),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u108 Z3114 108),(R (R Z7588 u28 28) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4785 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z5439 u117 117),Z1212,Z1212⟩,⟨(R Z2214 u44 44),Z6432,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3445⟩,⟨⟨Z599,(R Z4938 u93 93),Z599,Z599⟩,⟨(R u126 Z1539 126),(R (R Z5581 u93 93) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6843 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3666⟩,⟨⟨(R u1 Z825 1),Z5196,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1744 102),(R Z5811 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7220,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4623 u109 109) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R Z5344 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6184,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R Z4809 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5484 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6516,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3519⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5628 u109 109) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u55 Z2632 55),(R (R Z6936 u28 28) u92 92),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3756⟩,⟨⟨Z884,Z5219,Z884,Z884⟩,⟨Z1788,(R Z5838 u112 112),Z1788,Z1788⟩,⟨Z2923,Z7275,Z2923,Z2923⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5255,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,Z5964,Z1845,Z1845⟩,⟨(R u121 Z2960 121),Z7385,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4682,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5395 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,Z6276,Z2050,Z2050⟩,⟨Z3355,(R (R Z7743 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z465 u42 42),Z4871,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z5517 u93 93) u117 117),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u63 Z2417 63),Z6644,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z4995 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u92 92),(R Z5685 u109 109),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2701 84),(R (R (R Z7072 u28 28) u74 74) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R Z4402 u93 93),Z35,Z35⟩,⟨(R u84 Z1006 84),(R (R Z5294 u112 112) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1863,Z6040,Z1863,Z1863⟩,⟨(R u121 Z3046 121),(R (R Z7502 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4746,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5424 u93 93) u112 112),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6364 u28 28) u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3413,(R Z7840 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z546,(R Z4894 u117 117),Z546,Z546⟩,⟨(R Z1388 u92 92),(R (R Z5563 u93 93) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2515 57),Z6788,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨Z795,(R Z5036 u112 112),Z795,Z795⟩,⟨(R u65 Z1701 65),(R Z5794 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4459,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5324,Z1041,Z1041⟩,⟨(R u102 Z1962 102),(R Z6120 u74 74),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z3199 126),(R (R Z7592 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4792 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),(R Z5447 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),(R (R Z6456 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3452⟩,⟨⟨Z615,(R Z4944 u109 109),Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z5591 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2589,(R (R (R Z6891 u28 28) u74 74) u92 92),Z2589,Z2589⟩,Z3690⟩,⟨⟨(R u65 Z847 65),Z5202,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R (R Z5820 u109 109) u112 112),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z7241,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,Z4028⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4630 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,Z5349,Z1103,Z1103⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6200,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3322,Z7679,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4819 u93 93) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5489 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z6544 u28 28) u92 92),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3528⟩,⟨⟨(R Z673 u30 30),(R Z4967 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5633 u112 112),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2647,(R (R Z6961 u28 28) u92 92),Z2647,Z2647⟩,Z3775⟩,⟨⟨(R u84 Z894 84),(R Z5229 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R Z5844 u112 112),Z1805,Z1805⟩,⟨(R Z2927 u119 119),Z7298,(R Z2927 u119 119),(R Z2927 u119 119)⟩,(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z5235,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1816,(R Z5853 u117 117),Z1816,Z1816⟩,⟨(R u57 Z2941 57),(R (R Z7333 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z189,(R (R Z4635 u109 109) u117 117),Z189,Z189⟩,⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6224,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3327,(R (R Z7694 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z428 65),(R Z4831 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5495 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2321 u61 61),Z6572,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z4975 u93 93) u117 117),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5639 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,(R (R Z6995 u28 28) u92 92),Z2663,Z2663⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4347,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5281 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1851,Z5984,Z1851,Z1851⟩,⟨Z3018,(R (R Z7445 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z289 102),Z4722,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5401 u112 112),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u102 Z2059 102),Z6304,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3375,(R (R Z7751 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4879 u109 109) u117 117),Z514,Z514⟩,⟨Z1358,(R (R Z5528 u93 93) u117 117),Z1358,Z1358⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),Z6680,(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,Z3596⟩,⟨⟨Z762,(R Z5022 u112 112),Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z5691 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2707 84),(R (R (R Z7085 u28 28) u74 74) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4411 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5300,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨(R u121 Z3060 121),(R (R Z7526 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4770 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,(R Z5429 u93 93),Z1202,Z1202⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6392,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3427⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4929 u109 109),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,(R (R Z5569 u93 93) u112 112),Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R (R Z808 u79 79) u112 112),Z5042,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1728,(R Z5800 u112 112),Z1728,Z1728⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7181,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4488 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5333 u93 93) u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6144 u74 74),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 (R u55 Z3231 55) 63),(R (R Z7633 u28 28) u92 92),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4799 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5475,Z1224,Z1224⟩,⟨(R u108 Z2225 108),Z6476,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3489⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4952 u93 93),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1556,(R Z5618 u112 112),Z1556,Z1556⟩,⟨(R Z2608 u122 122),Z6906,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3718⟩,⟨⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1758 106),(R Z5826 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u55 Z2888 55),(R (R Z7252 u28 28) u92 92),(R u55 Z2888 55),(R u55 Z2888 55)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4255,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z906 84),(R Z5243 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7355 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4650 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5387,Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z6248,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,(R Z7716 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z441,Z4835,Z441,Z441⟩,⟨Z1288,(R Z5503 u117 117),Z1288,Z1288⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6592,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3568⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4983 u109 109),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1640,Z5650,Z1640,Z1640⟩,⟨Z2694,Z7002,Z2694,Z2694⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4391 u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z5286 u109 109),Z958,Z958⟩,⟨(R u108 Z1855 108),Z6004,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3022 57),(R (R Z7450 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z293 102),Z4736,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),Z5409,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2072 102),Z6324,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3382,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z522,(R Z4884 u112 112),Z522,Z522⟩,⟨Z1378,(R Z5553 u93 93),Z1378,Z1378⟩,⟨(R u46 Z2458 46),Z6719,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3615⟩,⟨⟨Z771,Z5026,Z771,Z771⟩,⟨(R u1 Z1675 1),(R Z5702 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u84 Z2711 84),(R Z7115 u74 74),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4442 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5313 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1897,Z6080,Z1897,Z1897⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7571,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5436 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,Z3437⟩,⟨⟨(R u108 Z581 108),(R Z4933 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5574 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R (R Z6840 u28 28) u92 92),Z2560,Z2560⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R Z5051 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1739 102),(R Z5807 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z7204,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4600,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5338 u93 93),Z1077,Z1077⟩,⟨Z1977,Z6172,Z1977,Z1977⟩,⟨(R u126 Z3305 126),(R (R Z7647 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4806 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,(R (R Z5481 u109 109) u112 112),Z1228,Z1228⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6500,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3503⟩,⟨⟨Z653,(R Z4958 u109 109),Z653,Z653⟩,⟨(R u63 Z1566 63),(R (R Z5625 u109 109) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u55 Z2625 55),(R (R Z6922 u28 28) u92 92),(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3739⟩,⟨⟨Z873,Z5216,Z873,Z873⟩,⟨Z1773,(R (R Z5832 u109 109) u117 117),Z1773,Z1773⟩,⟨Z2920,Z7265,Z2920,Z2920⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5251 u112 112),Z915,Z915⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5869 u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2957 121),Z7367,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4666 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5392 u109 109),Z1128,Z1128⟩,⟨Z2036,Z6264,Z2036,Z2036⟩,⟨Z3351,(R (R Z7738 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z461,(R Z4868 u109 109),Z461,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5514 u93 93) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2407 63),Z6620,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R Z4987 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5681 u109 109),Z1652,Z1652⟩,⟨Z2698,(R (R (R Z7058 u28 28) u74 74) u92 92),Z2698,Z2698⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4395 u93 93) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1000 84),(R Z5290 u109 109),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1860,(R Z6024 u52 52),Z1860,Z1860⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4743 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5419 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6352,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7784,Z3388,Z3388⟩⟩,⟨⟨Z543,Z4889,Z543,Z543⟩,⟨Z1385,(R (R Z5560 u93 93) u109 109),Z1385,Z1385⟩,⟨Z2507,(R (R Z6754 u28 28) u92 92),Z2507,Z2507⟩,Z3632⟩,⟨⟨Z779,(R (R Z5032 u109 109) u117 117),Z779,Z779⟩,⟨(R u65 Z1695 65),(R Z5791 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2732 55),(R (R (R Z7130 u28 28) u74 74) u92 92),(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4453 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z5319 u109 109),Z1027,Z1027⟩,⟨(R u102 Z1956 102),(R Z6108 u74 74),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7589 u28 28) u92 92),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4786,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z5440,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2216 108),Z6440,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3446⟩,⟨⟨Z602,Z4939,Z602,Z602⟩,⟨(R u126 Z1541 126),(R (R Z5582 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6845 u28 28) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3668⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),(R (R Z5817 u109 109) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z7227,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨Z163,(R (R Z4624 u109 109) u112 112),Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5345 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6188,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3319,Z7657,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),Z4810,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5485 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6524,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3521⟩,⟨⟨(R u46 Z659 46),(R Z4962 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5629 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),Z6937,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3759⟩,⟨⟨(R Z887 u20 20),(R Z5223 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,(R (R Z5839 u112 112) u117 117),Z1790,Z1790⟩,⟨Z2924,(R Z7276 u52 52),Z2924,Z2924⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4334,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5277 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1846 108),Z5968,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2961 121),(R (R Z7401 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4693 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5397 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z6284,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3357,(R (R Z7745 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z493,Z4873,Z493,Z493⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z5519 u93 93),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨(R u63 Z2418 63),(R Z6648 u52 52),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3591⟩,⟨⟨(R u7 Z722 7),Z4997,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z5687 u112 112),Z1656,Z1656⟩,⟨(R u84 Z2702 84),(R Z7073 u74 74),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4404 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R Z5295 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1864 108),Z6044,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z3047 121),(R (R Z7512 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4747 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R Z5425 u93 93),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6368,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3415⟩,⟨⟨Z547,Z4895,Z547,Z547⟩,⟨(R Z1389 u92 92),(R (R Z5564 u93 93) u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨Z796,(R Z5037 u112 112),Z796,Z796⟩,⟨(R u65 Z1704 65),(R Z5796 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4477,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1044,(R Z5327 u93 93),Z1044,Z1044⟩,⟨(R u102 Z1963 102),(R Z6124 u74 74),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3201 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4793,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z5449,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2221 108),Z6460,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3469⟩,⟨⟨Z618,(R Z4945 u112 112),Z618,Z618⟩,⟨(R u126 Z1546 126),Z5593,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,(R Z6892 u74 74),Z2596,Z2596⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5205,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),(R (R Z5821 u109 109) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 (R u55 Z2840 55) 63),(R (R Z7248 u28 28) u92 92),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4631 u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1105,Z5350,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6204,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,(R Z7685 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4820 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5490 u112 112) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2299 46),(R (R Z6548 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3534⟩,⟨⟨Z680,(R Z4970 u93 93),Z680,Z680⟩,⟨Z1606,(R (R Z5634 u112 112) u117 117),Z1606,Z1606⟩,⟨Z2649,(R (R Z6972 u28 28) u92 92),Z2649,Z2649⟩,Z3776⟩,⟨⟨Z895,(R Z5230 u93 93),Z895,Z895⟩,⟨Z1808,(R Z5845 u112 112),Z1808,Z1808⟩,⟨(R Z2928 u119 119),Z7300,(R Z2928 u119 119),(R Z2928 u119 119)⟩,(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4239 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R Z5239 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R u57 Z2945 57),Z7336,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5383 u112 112),Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z6236,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),Z4832,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5496,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6576,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3563⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4976 u93 93),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5640,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u119 119),(R (R Z6996 u28 28) u92 92),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z5282,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1852 108),Z5988,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7446 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z290,Z4724,Z290,Z290⟩,⟨(R u7 Z1146 7),Z5403,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,Z6308,Z2062,Z2062⟩,⟨Z3376,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z515,(R Z4880 u109 109),Z515,Z515⟩,⟨(R Z1363 u28 28),(R Z5529 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R Z6684 u52 52),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,Z3611⟩,⟨⟨Z765,Z5023,Z765,Z765⟩,⟨(R u1 Z1666 1),Z5695,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2708 84),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5303 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1893 u38 38),(R (R Z6064 u28 28) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R (R Z7528 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4776 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5431,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6404,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,Z3428⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4930 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1461,(R (R Z5570 u93 93) u112 112),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3653⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z5044,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5802,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u55 Z2826 55),Z7185,(R u55 Z2826 55),(R u55 Z2826 55)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4496,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5334 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6148 u74 74),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7644 u28 28) u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4800,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z5476,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,Z3498⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4953,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u63 Z1557 63),Z5619,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2611 u122 122),(R (R Z6907 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3719⟩,⟨⟨Z859,Z5213,Z859,Z859⟩,⟨Z1765,(R (R Z5828 u109 109) u117 117),Z1765,Z1765⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7254 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4259 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,Z5245,Z907,Z907⟩,⟨Z1825,(R Z5863 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2954 121),(R (R Z7357 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4654 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5388,Z1125,Z1125⟩,⟨(R Z2024 u119 119),Z6252,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3337,(R (R Z7733 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z443,(R Z4841 u109 109),Z443,Z443⟩,⟨Z1296,(R Z5509 u93 93),Z1296,Z1296⟩,⟨Z2401,(R Z6596 u52 52),Z2401,Z2401⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R Z4984 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5672 u109 109),Z1641,Z1641⟩,⟨Z2695,(R Z7007 u52 52),Z2695,Z2695⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4392 u93 93) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5287 u109 109),Z969,Z969⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z294,(R Z4737 u93 93),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5412 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2075,Z6328,Z2075,Z2075⟩,⟨Z3384,(R (R Z7760 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z535,(R (R Z4885 u112 112) u117 117),Z535,Z535⟩,⟨Z1379,(R Z5554 u93 93),Z1379,Z1379⟩,⟨Z2463,Z6720,Z2463,Z2463⟩,Z3616⟩,⟨⟨Z774,(R (R Z5029 u109 109) u112 112),Z774,Z774⟩,⟨(R u65 Z1689 65),Z5705,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2712 84),(R (R (R Z7118 u28 28) u74 74) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4443 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5314,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6084,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7578 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4780 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),Z5437,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),Z6424,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3441⟩,⟨⟨(R u108 Z590 108),Z4934,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2570,(R (R Z6841 u28 28) u92 92),Z2570,Z2570⟩,Z3663⟩,⟨⟨(R u1 Z821 1),(R Z5194 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1740 106),Z5808,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u55 Z2832 55),(R (R Z7205 u28 28) u92 92),(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4603,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6176,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3315 u112 112) u127 127),(R (R Z7649 u28 28) u92 92),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4807,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R Z5482 u109 109),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6508,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3505⟩,⟨⟨Z654,(R Z4959 u112 112),Z654,Z654⟩,⟨Z1574,(R Z5626 u109 109),Z1574,Z1574⟩,⟨(R u55 Z2626 55),Z6923,(R u55 Z2626 55),(R u55 Z2626 55)⟩,Z3742⟩,⟨⟨Z881,Z5217,Z881,Z881⟩,⟨Z1779,(R (R Z5833 u109 109) u117 117),Z1779,Z1779⟩,⟨Z2921,Z7272,Z2921,Z2921⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4289,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5253,Z917,Z917⟩,⟨(R (R Z1843 u44 44) u52 52),Z5956,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2958 121),Z7370,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R Z4667 u112 112),Z247,Z247⟩,⟨Z1129,(R (R Z5393 u109 109) u117 117),Z1129,Z1129⟩,⟨Z2047,Z6268,Z2047,Z2047⟩,⟨Z3352,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z462 u42 42),(R Z4869 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1319,(R Z5515 u93 93),Z1319,Z1319⟩,⟨(R u63 Z2411 63),Z6632,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3578⟩,⟨⟨(R u7 Z716 7),Z4988,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u92 92),(R (R Z5683 u109 109) u117 117),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u84 Z2699 84),(R Z7059 u74 74),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4396 u93 93) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z5292 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1861 108),(R Z6032 u74 74),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z3033 57),(R (R Z7491 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4744 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5422 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),Z6356,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7821 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z544 u79 79),(R Z4890 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1386,(R (R Z5561 u93 93) u109 109),Z1386,Z1386⟩,⟨(R u57 Z2509 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩,⟨⟨Z780,(R Z5033 u109 109),Z780,Z780⟩,⟨(R u65 Z1698 65),(R (R Z5792 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2735 55),(R (R (R Z7131 u28 28) u74 74) u92 92),(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4455 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5320 u112 112),Z1032,Z1032⟩,⟨(R u102 Z1957 102),(R Z6112 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3195 126),(R (R Z7590 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4787,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z5441,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2217 108),(R Z6444 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3447⟩,⟨⟨Z606,Z4940,Z606,Z606⟩,⟨(R u126 Z1542 126),(R Z5584 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z6846 u28 28) u52 52) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u65 Z843 65),(R Z5200 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5818 u109 109) u112 112),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u55 Z2837 55),(R (R Z7228 u28 28) u92 92),(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4627 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5346,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3320,(R Z7671 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z387,(R Z4813 u93 93),Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z5486 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6528 u52 52),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3522⟩,⟨⟨Z663,Z4963,Z663,Z663⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5630 u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2642,Z6939,Z2642,Z2642⟩,Z3762⟩,⟨⟨(R u84 Z891 84),(R (R Z5227 u93 93) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R Z5840 u112 112),Z1791,Z1791⟩,⟨(R Z2925 u119 119),Z7280,(R Z2925 u119 119),(R Z2925 u119 119)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4341 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R Z5278 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1847,Z5972,Z1847,Z1847⟩,⟨(R u121 Z2962 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4699,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5398 u112 112),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R Z2053 u38 38),(R Z6288 u52 52),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3359,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z500,(R (R Z4876 u109 109) u112 112),Z500,Z500⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5524 u93 93) u109 109),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u63 Z2420 63),Z6656,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3593⟩,⟨⟨(R u7 Z723 7),(R Z4998 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u92 92),(R Z5688 u112 112),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2703,(R Z7075 u74 74),Z2703,Z2703⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4406 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1009 84),(R Z5296 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1867,Z6048,Z1867,Z1867⟩,⟨(R u121 Z3048 121),Z7515,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4748,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R Z5426 u93 93),Z1191,Z1191⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6376,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3422⟩,⟨⟨Z548,Z4922,Z548,Z548⟩,⟨(R Z1390 u92 92),(R (R Z5566 u93 93) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2524 57),Z6795,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3645⟩,⟨⟨Z798,(R (R Z5038 u112 112) u117 117),Z798,Z798⟩,⟨Z1706,(R Z5797 u112 112),Z1706,Z1706⟩,⟨(R u126 Z2813 126),(R (R Z7143 u52 52) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4482 u109 109),Z88,Z88⟩,⟨Z1046,(R Z5328 u93 93),Z1046,Z1046⟩,⟨(R u102 Z1966 102),(R Z6128 u74 74),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z3203 126),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4794,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z5451,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2222 108),Z6464,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3471⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨Z1553,(R Z5594 u117 117),Z1553,Z1553⟩,⟨Z2598,(R Z6894 u74 74),Z2598,Z2598⟩,Z3694⟩,⟨⟨(R u65 Z851 65),Z5206,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1753 106),(R Z5823 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 (R u55 Z2842 55) 63),(R (R Z7249 u28 28) u92 92),(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4632 u109 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,(R Z5356 u112 112),Z1107,Z1107⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6208,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3324,(R (R Z7689 u28 28) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4822 u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),(R Z5491 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2302 46),(R (R Z6552 u28 28) u92 92),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3545⟩,⟨⟨Z681,(R (R Z4971 u93 93) u109 109),Z681,Z681⟩,⟨Z1614,(R Z5635 u112 112),Z1614,Z1614⟩,⟨(R Z2660 u119 119),(R (R Z6982 u28 28) u92 92),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3778⟩,⟨⟨Z897,(R (R Z5231 u93 93) u117 117),Z897,Z897⟩,⟨Z1813,(R (R Z5847 u112 112) u117 117),Z1813,Z1813⟩,⟨(R Z2929 u119 119),Z7313,(R Z2929 u119 119),(R Z2929 u119 119)⟩,(R Z4225 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31473 ok31473)
